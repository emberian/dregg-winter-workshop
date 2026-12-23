-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SemVmHiddenPointerTables
import Dsig.Piop.ZeroSuffix

/-! # `PanZk.Zkvm.SemVmHiddenPointerRows` — the hosts' row sums as one sum-check

`SemVmHiddenPointerTables` has the row side of one host: its terms `rowT`, its target on its own
shares, and its gap. A link's verifier runs one row sum-check for all its hosts, over as many
variables as the host with most rows has (`rn`). Host `k`'s terms are placed on the zero suffix past
its own `n k` variables (`Dsig.Piop.ZeroSuffix.padTerms`), so the hosts enter together, none has a
coin of its own, and each ends at a prefix of the one point.

* `rowTAll`: the terms of every host. `rowTAll_cube`: they sum to the hosts' row sums; `rowTAll_end`:
  at a point `ρ` they are, host by host, the selector of the zero suffix past `n k` times the host's
  terms at `ρ.take (n k)`; `rowTAll_valid`, `rowTAll_deg`: terms of degree `D`, as one host's are.
* `targetAll`: the one target `access + λ2 rv + λ Σ_k live_k Σ_i α_ki π(r_i)`, on the index side's
  `access` and `rv` themselves: the hosts send no shares. `all_gap`: the sum less the target is
  `PointerLink.rowGap` of `Σ_k A_k`, `Σ_k R_k` and the sum `OkSum` of the hosts' mirror sums.
* `OkSum_rejects`: a chunk of some host that is not one-hot makes `OkSum` vanish on as few coins and
  index points as it makes that host's own mirror sum vanish (`PLink.Ok_rejects`): the other hosts'
  mirror weights are other coins, and whatever they are, the host's own are counted (`count_mid`,
  `lin_affine_count`).
-/

namespace PanZk.Zkvm.HiddenPointer

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.PointerLink CommRingOps LawfulCommRing
open Dsig.Piop.ZeroSuffix (padTerms padTerms_cube padTerms_mle padTerms_valid padTerms_deg cubeSum_range evalMle_range)

/-! ## 1. Counting -/

section Count

theorem sum_map_add' {α : Type} (f g : α → Nat) : ∀ l : List α,
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | a :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_add' f g l]
    omega

theorem length_filter_sum {α : Type} (q : α → Bool) : ∀ l : List α,
    (l.filter q).length = (l.map fun x => if q x = true then 1 else 0).sum
  | [] => rfl
  | a :: l => by
    rw [List.filter_cons, List.map_cons, List.sum_cons, ← length_filter_sum q l]
    cases q a
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), Nat.zero_add]
    · rw [ite_eq_left rfl, ite_eq_left rfl, List.length_cons, Nat.add_comm]

/-- Counting pairs by either side first. -/
theorem sum_filter_swap {α β : Type} (q : α → β → Bool) (l' : List β) : ∀ l : List α,
    (l.map fun m => (l'.filter fun s => q m s).length).sum = (l'.map fun s => (l.filter fun m => q m s).length).sum
  | [] => by
    show 0 = (l'.map fun _ => 0).sum
    induction l' with
    | nil => rfl
    | cons b l' ih =>
      rw [List.map_cons, List.sum_cons, Nat.zero_add]
      exact ih
  | m :: l => by
    rw [List.map_cons, List.sum_cons, sum_filter_swap q l' l, length_filter_sum (fun s => q m s) l',
      ← sum_map_add']
    congr 1
    refine List.map_congr_left fun s _ => ?_
    rw [List.filter_cons]
    cases q m s
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), Nat.zero_add]
    · rw [ite_eq_left rfl, ite_eq_left rfl, List.length_cons, Nat.add_comm]

/-- **A bad event of the coins in the middle, whatever the coins before and after them.** -/
theorem count_mid {α : Type} (S : List α) (a b c X : Nat) (P : List α → Bool)
    (h : ∀ p ∈ tuples S a, ∀ s ∈ tuples S c,
      ((tuples S b).filter fun m => P (p ++ (m ++ s))).length * S.length ≤ X * S.length ^ b) :
    ((tuples S (a + (b + c))).filter P).length * S.length ≤ X * S.length ^ (a + (b + c)) := by
  have h' := count_compose S a (b + c) 0 X (fun _ => false) P
    (by rw [List.filter_eq_nil_iff.mpr (fun _ _ => by decide)]; simp) (fun p hp _ => ?_)
  · rwa [Nat.zero_add] at h'
  rw [tuples_append_count, sum_filter_swap]
  have hs := sum_split (tuples S c) (fun _ => false)
    (fun s => ((tuples S b).filter fun m => P (p ++ (m ++ s))).length) (S.length ^ b) (X * S.length ^ b) S.length
    (fun s _ => filter_tuples_le S _ b) (fun s hs _ => h p hp s hs)
  rw [List.filter_eq_nil_iff.mpr (fun _ _ => by decide), List.length_nil, Nat.zero_mul, Nat.zero_add] at hs
  have h2 := Nat.mul_le_mul_right (X * S.length ^ b) (tuples_length_le S c)
  have e : X * S.length ^ (b + c) = S.length ^ c * (X * S.length ^ b) := by
    rw [Nat.pow_add, Nat.mul_comm (S.length ^ c), Nat.mul_assoc]
  rw [e]
  exact Nat.le_trans hs h2

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- **A combination of values not all zero, and a constant, vanishes for at most a `k / |S|` fraction
of the `k` scalars** (`Twist.lin_zero_count` with a constant). -/
theorem lin_affine_count (S : List R) (hS : S.Nodup) (c : R) (as : List R) (hne : ∃ a, a ∈ as ∧ a ≠ zero) :
    ((tuples S as.length).filter (fun gs => decide (linComb c as gs = zero))).length * S.length
      ≤ as.length * S.length ^ as.length := by
  have hdead : linLive c as [] = false := by
    obtain ⟨a, ha, hne⟩ := hne
    cases as with
    | nil => simp at ha
    | cons a' as' =>
      show (decide (c = zero) && (a' :: as').all (fun a => decide (a = zero))) = false
      cases h : (a' :: as').all (fun a => decide (a = zero)) with
      | false => simp
      | true => exact absurd (of_decide_eq_true (List.all_eq_true.mp h a ha)) hne
  have h := rbr_count S (linLive c as) (fun _ => 1) as.length
    (fun pref hlen hd => linLive_flip S hS as pref c hlen hd) as.length [] (by simp) hdead
  rw [countLive_eq_filter_length, degSum_const _ 1 as.length _ (fun _ _ => rfl), Nat.mul_one] at h
  have hc : (tuples S as.length).filter (fun gs => linLive c as ([] ++ gs))
      = (tuples S as.length).filter (fun gs => decide (linComb c as gs = zero)) := by
    apply List.filter_congr
    intro gs hgs
    rw [List.nil_append, linLive_full as gs c (tuples_length S _ gs hgs)]
  rw [hc] at h
  exact h

omit [DecidableEq R] in
/-- A sum of which one term is another's. -/
theorem sumTo_update (f g : Nat → R) (k₀ : Nat) : ∀ K, k₀ < K → (∀ k, k < K → k ≠ k₀ → f k = g k) →
    sumTo f K = add (sub (sumTo g K) (g k₀)) (f k₀)
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | K + 1, h, hfg => by
    show add (sumTo f K) (f K) = add (sub (add (sumTo g K) (g K)) (g k₀)) (f k₀)
    by_cases hk : k₀ = K
    · rw [sumTo_congr K (fun k hk' => hfg k (by omega) (by omega)), hk]
      field_alg
    · rw [sumTo_update f g k₀ K (by omega) (fun k hk' hne => hfg k (by omega) hne),
        hfg K (by omega) (fun h' => hk h'.symm)]
      field_alg

/-- A slice that misses the middle list does not depend on it. -/
theorem slice_indep {α : Type} (pre mid mid' suf : List α) (o len : Nat) (hm : mid.length = mid'.length)
    (h : o + len ≤ pre.length ∨ pre.length + mid.length ≤ o) :
    ((pre ++ (mid ++ suf)).drop o).take len = ((pre ++ (mid' ++ suf)).drop o).take len := by
  rcases h with h | h
  · rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega)]
  · congr 1
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_drop, List.getElem?_drop, List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega), hm]

end Count

namespace PLink

/-! ## 2. The terms of every host -/

section All

variable {R : Type} [LawfulField R] [DecidableEq R] (L : PLink R)

/-- The variables of the one row sum-check: the most a host has. -/
def rn : Nat := L.rv.foldr max 0

omit [LawfulField R] [DecidableEq R] in
theorem le_foldr_max : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.foldr max 0
  | [], _, h => by simp at h
  | a :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max l x h) (Nat.le_max_right _ _)

omit [LawfulField R] [DecidableEq R] in
theorem n_le_rn {k : Nat} (hk : k < L.K) : L.n k ≤ L.rn :=
  le_foldr_max _ _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

omit [DecidableEq R] in
theorem rowT_ne (z r : List R) (lam lam2 : R) (k : Nat) : ∀ t ∈ L.rowT z r lam lam2 k, t.2 ≠ [] := by
  intro t ht
  simp only [rowT, One.rowTerms, List.mem_cons, List.mem_map, List.mem_range] at ht
  rcases ht with rfl | rfl | ⟨i, _, rfl⟩ <;> simp

omit [DecidableEq R] in
theorem rowT_len (z r : List R) (lam lam2 : R) (k : Nat) : ∀ t ∈ L.rowT z r lam lam2 k, t.2.length ≤ L.D := by
  intro t ht
  simp only [rowT, One.rowTerms, List.mem_cons, List.mem_map, List.mem_range] at ht
  unfold D
  rcases ht with rfl | rfl | ⟨i, _, rfl⟩
  · simp; omega
  · simp; omega
  · simp; omega

/-- The summand of the one row sum-check: every host's terms, host `k`'s on the zero suffix past
its `n k` variables. -/
def rowTAll (z r : List R) (lam lam2 : R) : List (Term R) :=
  (List.range L.K).flatMap fun k => padTerms (L.n k) (L.rowT z r lam lam2 k)

omit [DecidableEq R] in
theorem rowTAll_valid (z r : List R) (lam lam2 : R) : TermsValid (L.rowTAll z r lam lam2) := by
  intro t ht
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp ht
  exact padTerms_valid _ _ t hk

omit [DecidableEq R] in
theorem rowTAll_deg (z r : List R) (lam lam2 : R) : ∀ t ∈ L.rowTAll z r lam lam2, ∀ i, termDeg t i ≤ L.D := by
  intro t ht i
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp ht
  exact padTerms_deg _ L.D _ (L.rowT_len z r lam lam2 k) t hk i

omit [DecidableEq R] in
/-- **The sum of every host's terms is the hosts' row sums.** -/
theorem rowTAll_cube (z r : List R) (lam lam2 : R) :
    cubeSum (L.rowTAll z r lam lam2) L.rn = sumTo (fun k => cubeSum (L.rowT z r lam lam2 k) (L.n k)) L.K := by
  unfold rowTAll
  rw [cubeSum_range]
  exact sumTo_congr _ fun k hk => padTerms_cube (L.n k) L.rn (L.n_le_rn hk) _ (L.rowT_ne z r lam lam2 k)

omit [DecidableEq R] in
/-- **What the one row sum-check ends at**: host by host, the selector of the zero suffix past the
host's variables times the host's terms at its prefix of the point. -/
theorem rowTAll_end (z r ρ : List R) (lam lam2 : R) (hρ : ρ.length = L.rn) :
    evalMle (L.rowTAll z r lam lam2) ρ
      = sumTo (fun k => mul (ZeroSuffix.suffix (L.n k) ρ) (evalMle (L.rowT z r lam lam2 k) (ρ.take (L.n k)))) L.K := by
  unfold rowTAll
  rw [evalMle_range]
  exact sumTo_congr _ fun k hk =>
    padTerms_mle (L.n k) ρ (by rw [hρ]; exact L.n_le_rn hk) _ (L.rowT_ne z r lam lam2 k)

/-- Host `k`'s rows that are ports, weighed, times its mirror weights against `π`. -/
def livePi (z r : List R) (k : Nat) : R :=
  mul (sumTo (eqTab ((L.τ z k).take (L.pv k))) (L.P k))
    (sumTo (fun i => mul ((L.α z k).getD i zero) (piW (L.sl r i))) L.d)

/-- The target of the one row sum-check (`row_target`): `access + λ2 rv + λ Σ_k live_k Σ_i α_ki π(r_i)`. -/
def targetAll (z r : List R) (lam lam2 acc rv : R) : R :=
  add (add acc (mul lam2 rv)) (mul lam (sumTo (fun k => L.livePi z r k) L.K))

/-- The sum of the hosts' mirror sums. -/
def OkSum (z r : List R) : R := sumTo (fun k => L.Ok z r k) L.K

/-- **The row sum of every host less the one target is the row gap** of the index side's `access` and
`rv` against the hosts' sums. -/
theorem all_gap (hL : L.Valid) (z r : List R) (hz : z.length = L.N0) (lam lam2 acc rv : R) :
    sub (cubeSum (L.rowTAll z r lam lam2) L.rn) (L.targetAll z r lam lam2 acc rv)
      = rowGap (sumTo (fun k => L.Ak z r k) L.K) (sumTo (fun k => L.Rk z k) L.K) (L.OkSum z r) acc rv [lam, lam2] := by
  have hk : ∀ k, k < L.K → cubeSum (L.rowT z r lam lam2 k) (L.n k)
      = add (add (add (L.Ak z r k) (mul lam2 (L.Rk z k))) (mul lam (L.Ok z r k))) (mul lam (L.livePi z r k)) := by
    intro k hk
    have h := L.row_gap hL z r hz lam lam2 zero zero k hk
    have e : cubeSum (L.rowT z r lam lam2 k) (L.n k)
        = add (sub (cubeSum (L.rowT z r lam lam2 k) (L.n k)) (L.target z r lam lam2 zero zero k))
            (L.target z r lam lam2 zero zero k) := by
      field_alg
    rw [e, h]
    show add (sub (add (add (L.Ak z r k) (mul lam2 (L.Rk z k))) (mul lam (L.Ok z r k))) (add zero (mul lam2 zero)))
        (add (add zero (mul lam2 zero)) (mul (mul lam (sumTo (eqTab ((L.τ z k).take (L.pv k))) (L.P k)))
          (sumTo (fun i => mul ((L.α z k).getD i zero) (piW (L.sl r i))) L.d)))
      = add (add (add (L.Ak z r k) (mul lam2 (L.Rk z k))) (mul lam (L.Ok z r k)))
          (mul lam (mul (sumTo (eqTab ((L.τ z k).take (L.pv k))) (L.P k))
            (sumTo (fun i => mul ((L.α z k).getD i zero) (piW (L.sl r i))) L.d)))
    field_alg
  rw [L.rowTAll_cube, sumTo_congr L.K hk, sumTo_add, sumTo_add, sumTo_add, sumTo_mul_left, sumTo_mul_left,
    sumTo_mul_left]
  show sub (add (add (add (sumTo (fun k => L.Ak z r k) L.K) (mul lam2 (sumTo (fun k => L.Rk z k) L.K)))
        (mul lam (sumTo (fun k => L.Ok z r k) L.K))) (mul lam (sumTo (fun k => L.livePi z r k) L.K)))
      (add (add acc (mul lam2 rv)) (mul lam (sumTo (fun k => L.livePi z r k) L.K)))
    = sub (add (add (sumTo (fun k => L.Ak z r k) L.K) (mul lam2 (sumTo (fun k => L.Rk z k) L.K)))
        (mul lam (sumTo (fun k => L.Ok z r k) L.K))) (add acc (mul lam2 rv))
  field_alg

end All

/-! ## 3. A chunk that is not one-hot, in the sum of the mirror sums -/

section MirrorSum

variable {R : Type} [LawfulField R] [DecidableEq R] (L : PLink R)

/-- **A chunk that is not one-hot is caught by the coins and the index point, in the hosts' sum.** If
chunk `i₀` of port `p₀` of lane `u₀` of host `k₀` is not one-hot, the sum of the hosts' mirror sums
vanishes on at most `(2 w_{i₀} + (pv + m) + d) / |S|` of the coins `z` and the index points `r`,
counted together: what `PLink.Ok_rejects` counts for host `k₀` alone. -/
theorem OkSum_rejects (h2 : Char2 R) (S : List R) (hS : S.Nodup) (hL : L.Valid) (k₀ i₀ p₀ u₀ : Nat) (hk : k₀ < L.K)
    (hi : i₀ < L.d) (hp : p₀ < L.P k₀) (hu : u₀ < 2 ^ L.m k₀)
    (hbad : ¬ OneHot (L.chunk k₀ i₀ (p₀ + 2 ^ L.pv k₀ * u₀)) (L.wd i₀)) :
    ((tuples S (L.w + L.N0)).filter fun v => decide (L.OkSum (v.drop L.w) (v.take L.w) = zero)).length * S.length
      ≤ (2 * L.wd i₀ + (L.n k₀ + L.d)) * S.length ^ (L.w + L.N0) := by
  have hp' : p₀ < 2 ^ L.pv k₀ := Nat.lt_of_lt_of_le hp (hL.fit _ hk)
  let x₀ := p₀ + 2 ^ L.pv k₀ * u₀
  have hx : x₀ < 2 ^ L.n k₀ := by
    unfold n; rw [Nat.pow_add]
    calc x₀ < 2 ^ L.pv k₀ + 2 ^ L.pv k₀ * u₀ := by show _ + _ < _; omega
      _ = 2 ^ L.pv k₀ * (u₀ + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ 2 ^ L.pv k₀ * 2 ^ L.m k₀ := Nat.mul_le_mul_left _ hu
  have hmod : x₀ % 2 ^ L.pv k₀ < L.P k₀ := by
    show (_ + _) % _ < _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp']; exact hp
  have hA := slotDefect_count h2 S hS (L.chunk k₀) L.wd L.sh L.w i₀ x₀ (L.sh_wd_le hi) hbad
  refine count_compose S L.w L.N0 _ _ _ _ hA (fun r hr hAr => ?_)
  have hlr := tuples_length S _ r hr
  have hne : rowMirror (L.chunk k₀) L.wd L.sh (L.pv k₀) (L.P k₀) i₀ x₀ r ≠ zero := by
    rw [rowMirror_port _ _ _ _ _ _ _ _ hmod]
    intro h0; rw [decide_eq_true h0] at hAr; exact absurd hAr (by decide)
  let f : Nat → List R → R := fun i t => mle (fun x => rowMirror (L.chunk k₀) L.wd L.sh (L.pv k₀) (L.P k₀) i x r) t
  obtain ⟨c, hc⟩ := offset_split L.rv k₀ (by rw [L.len_rv]; exact hk)
  rw [L.getD_rv hk] at hc
  let a := 7 + (L.rv.take k₀).sum
  have hB1 : ((tuples S L.N1).filter fun z₁ => decide (f i₀ (hostPt L.rv k₀ ((z₁.drop 7).take L.rv.sum)) = zero)).length
      * S.length ≤ L.n k₀ * S.length ^ L.N1 := by
    have h := count_slice S a (L.n k₀) (c + L.K) (L.n k₀) (fun t => decide (f i₀ t = zero))
      (mle_zero_count S hS _ _ ⟨x₀, hx, hne⟩)
    have he : a + (L.n k₀ + (c + L.K)) = L.N1 := by
      unfold N1; show 7 + (L.rv.take k₀).sum + _ = _; omega
    rw [he] at h
    refine Nat.le_trans (Nat.le_of_eq ?_) h
    congr 2
    apply List.filter_congr
    intro z hz
    have := tuples_length S _ z hz
    unfold hostPt
    rw [L.getD_rv hk, List.drop_take, List.take_take, List.drop_drop]
    congr 4
    omega
  refine count_compose S L.N1 (L.K * L.d) _ _ _ _ hB1 (fun z₁ hz₁ hBz => ?_)
  have hl₁ := tuples_length S _ z₁ hz₁
  have hne2 : f i₀ (hostPt L.rv k₀ ((z₁.drop 7).take L.rv.sum)) ≠ zero := fun h0 => by
    rw [decide_eq_true h0] at hBz; exact absurd hBz (by decide)
  let vals : List R := (List.range L.d).map fun i => f i (hostPt L.rv k₀ ((z₁.drop 7).take L.rv.sum))
  have hlen : vals.length = L.d := by simp [vals]
  obtain ⟨e, he⟩ : ∃ e, L.K * L.d = k₀ * L.d + (L.d + e) := by
    have : (k₀ + 1) * L.d ≤ L.K * L.d := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, Nat.one_mul] at this
    exact ⟨L.K * L.d - k₀ * L.d - L.d, by omega⟩
  rw [he]
  refine count_mid S (k₀ * L.d) L.d e L.d _ (fun pre hpre suf hsuf => ?_)
  have hlp := tuples_length S _ pre hpre
  have hls := tuples_length S _ suf hsuf
  -- the coins with a middle `mid`: their length, their row points and their mirror weights
  have hZl : ∀ mid : List R, mid.length = L.d → (z₁ ++ (pre ++ (mid ++ suf))).length = L.N0 := fun mid hm => by
    simp only [List.length_append, hl₁, hlp, hls, hm]
    unfold N0; omega
  have h1 : ∀ mid : List R, (z₁ ++ (pre ++ (mid ++ suf))).take L.N1 = z₁ := fun mid => by
    rw [← hl₁, List.take_left]
  have h3 : ∀ mid : List R, (z₁ ++ (pre ++ (mid ++ suf))).drop L.N1 = pre ++ (mid ++ suf) := fun mid => by
    rw [← hl₁, List.drop_left]
  have hτ : ∀ (mid : List R) (k : Nat), L.τ (z₁ ++ (pre ++ (mid ++ suf))) k = hostPt L.rv k ((z₁.drop 7).take L.rv.sum) :=
    fun mid k => by unfold τ τs; rw [h1]
  have hα₀ : ∀ mid : List R, mid.length = L.d → L.α (z₁ ++ (pre ++ (mid ++ suf))) k₀ = mid := fun mid hm => by
    unfold α
    rw [h3, List.drop_left' hlp, List.take_left' hm]
  have hαk : ∀ mid mid' : List R, mid.length = L.d → mid'.length = L.d → ∀ k, k ≠ k₀ →
      L.α (z₁ ++ (pre ++ (mid ++ suf))) k = L.α (z₁ ++ (pre ++ (mid' ++ suf))) k := fun mid mid' hm hm' k hkk => by
    unfold α
    rw [h3, h3]
    refine slice_indep pre mid mid' suf (k * L.d) L.d (hm.trans hm'.symm) ?_
    rw [hlp, hm]
    rcases Nat.lt_or_gt_of_ne hkk with hlt | hgt
    · left
      have := Nat.mul_le_mul_right L.d (show k + 1 ≤ k₀ by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    · right
      have := Nat.mul_le_mul_right L.d (show k₀ + 1 ≤ k by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
  have hm0 : (List.replicate L.d (zero : R)).length = L.d := List.length_replicate
  obtain ⟨C, hC⟩ : ∃ C : R, C = sub (L.OkSum (z₁ ++ (pre ++ (List.replicate L.d zero ++ suf))) r)
      (L.Ok (z₁ ++ (pre ++ (List.replicate L.d zero ++ suf))) r k₀) := ⟨_, rfl⟩
  have hsum : ∀ mid : List R, mid.length = L.d →
      L.OkSum (z₁ ++ (pre ++ (mid ++ suf))) r = linComb C vals mid := fun mid hm => by
    unfold OkSum at hC ⊢
    rw [sumTo_update (fun k => L.Ok (z₁ ++ (pre ++ (mid ++ suf))) r k)
      (fun k => L.Ok (z₁ ++ (pre ++ (List.replicate L.d zero ++ suf))) r k) k₀ L.K hk (fun k hk' hkk => by
        rw [L.Ok_eq _ _ (hZl mid hm) k hk', L.Ok_eq _ _ (hZl _ hm0) k hk', hτ, hτ, hαk mid _ hm hm0 k hkk]),
      ← hC, L.Ok_eq _ _ (hZl mid hm) k₀ hk, hτ, hα₀ mid hm, linComb_eq_dot, linComb_eq_dot, zero_add]
  have hcnt := lin_affine_count S hS C vals ⟨_, List.mem_map.mpr ⟨i₀, List.mem_range.mpr hi, rfl⟩, hne2⟩
  rw [hlen] at hcnt
  refine Nat.le_trans (Nat.le_of_eq ?_) hcnt
  congr 2
  apply List.filter_congr
  intro mid hmid
  have hm := tuples_length S _ mid hmid
  show decide (L.OkSum ((r ++ (z₁ ++ (pre ++ (mid ++ suf)))).drop L.w) ((r ++ (z₁ ++ (pre ++ (mid ++ suf)))).take L.w) = zero)
    = decide (linComb C vals mid = zero)
  rw [← hlr, List.take_left, List.drop_left, hsum mid hm]

end MirrorSum

end PLink

#assert_std_axioms count_mid lin_affine_count sumTo_update slice_indep PLink.rowTAll_cube PLink.rowTAll_end
  PLink.rowTAll_valid PLink.rowTAll_deg PLink.all_gap PLink.OkSum_rejects

end PanZk.Zkvm.HiddenPointer
