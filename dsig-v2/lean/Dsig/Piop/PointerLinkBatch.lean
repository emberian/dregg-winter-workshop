/-
# `Dsig.Piop.PointerLinkBatch` — pointers as products of chunks, and the batched one-hot check

Two facts the row side of `crates/dsig-slab/src/pointer_link.rs` rests on.

* `pointer_product`: if every chunk of a pointer is one-hot, the product of the chunk
  extensions at the slices of the index point is `eq(r, σ)`, the extension of the indicator of
  the whole pointer `σ = Σ_i σ_i 2^{s_i}` (low chunk first, as the Rust packs it). The Rust
  module doc's `prod_i e_i~(r_i, u) = eq(r, sigma(u))`.
* `batched_onehot_rejects` (Hotwire Lemma 4.2, characteristic 2): the `λ` term of the row
  sum-check of one host,

    `Σ_u eq(τ_k, u) Σ_q α_q (ẽ_{q,u}(r_{i(q)}) ẽ_{q,u}(1 - r_{i(q)}) - π(r_{i(q)}))`,

  with `q` running over the (port, chunk) slots, is zero on at most a
  `(2 w_i + m + Q) / |S|` fraction of `(r, τ_k, α) ∈ S^(w + m + Q)` as soon as one chunk of one
  row (enabled or not) is not one-hot. The bound is per variable (Schwartz–Zippel by rounds:
  `2 w_i` from the mirror lemma, `m` from the row point, `Q` from the slot weights), so it is
  weaker than the paper's total-degree `m + 1 + 2 w_i` by `Q - 1` in the numerator.

  The count is over `r` first, then `τ_k`, then `α`. In the protocol `r` is drawn after `τ_k` and
  `α` (it is the index sum-check's point), but a count over the product set does not depend on the
  order, and the event is a polynomial identity in all three.

  The count's last two stages do not look at what a defect is (`batched_defect_rejects`), so the
  same bound holds when the rows' defects differ, as they do when a host's rows are its ports and
  a row of no port holds no pointer (`PointerLinkRows.rows_onehot_rejects`).
-/
import Dsig.Piop.PointerLinkMirror

namespace Dsig.Piop.PointerLink

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## 1. Counting through a block of the challenges -/

section Blocks

variable {α : Type}

/-- A predicate of the last `b` challenges: the first `a` do not matter. -/
theorem count_drop (S : List α) (a b X : Nat) (P : List α → Bool)
    (h : ((tuples S b).filter P).length * S.length ≤ X * S.length ^ b) :
    ((tuples S (a + b)).filter (fun z => P (z.drop a))).length * S.length
      ≤ X * S.length ^ (a + b) := by
  have h' := count_compose S a b 0 X (fun _ => false) (fun z => P (z.drop a))
    (by rw [List.filter_eq_nil_iff.mpr (fun _ _ => by decide)]; simp)
    (fun p hp _ => by
      have hl := tuples_length S a p hp
      have : (tuples S b).filter (fun s => P ((p ++ s).drop a)) = (tuples S b).filter P := by
        apply List.filter_congr
        intro s _
        rw [← hl, List.drop_left]
      rw [this]
      exact h)
  simpa using h'

/-- A predicate of the first `b` challenges: the last `c` do not matter. -/
theorem count_take (S : List α) (b c X : Nat) (P : List α → Bool)
    (h : ((tuples S b).filter P).length * S.length ≤ X * S.length ^ b) :
    ((tuples S (b + c)).filter (fun z => P (z.take b))).length * S.length
      ≤ X * S.length ^ (b + c) := by
  have h' := count_compose S b c X 0 P (fun z => P (z.take b)) h
    (fun p hp hPp => by
      have hl := tuples_length S b p hp
      have : (tuples S c).filter (fun s => P ((p ++ s).take b)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro s _
        rw [← hl, List.take_left, hPp]
        decide
      rw [this]
      simp)
  simpa using h'

/-- A predicate of the challenges `s .. s + b`. -/
theorem count_slice (S : List α) (s b c X : Nat) (P : List α → Bool)
    (h : ((tuples S b).filter P).length * S.length ≤ X * S.length ^ b) :
    ((tuples S (s + (b + c))).filter (fun z => P ((z.drop s).take b))).length * S.length
      ≤ X * S.length ^ (s + (b + c)) :=
  count_drop S s (b + c) X (fun z => P (z.take b)) (count_take S b c X P h)

end Blocks

/-! ## 2. A pointer is the product of its chunks -/

section Product

variable {R : Type} [LawfulCommRing R]

theorem mle_ind_cons (a : Nat) (x : R) (xs : List R) :
    mle (ind a) (x :: xs) = mul (bitFactor a x) (mle (ind (a / 2)) xs) := by
  show mle (foldLow (ind a) x) xs = _
  rw [foldLow_ind, mle_scale]

/-- **The indicator splits over low and high variables.** -/
theorem mle_ind_append : ∀ (a : Nat) (xs ys : List R),
    mle (ind a) (xs ++ ys)
      = mul (mle (ind (a % 2 ^ xs.length)) xs) (mle (ind (a / 2 ^ xs.length)) ys)
  | a, [], ys => by
    show mle (ind a) ys = mul (bitVal (decide (0 = a % 2 ^ 0))) (mle (ind (a / 2 ^ 0)) ys)
    rw [Nat.pow_zero, Nat.mod_one, Nat.div_one]
    exact (one_mul _).symm
  | a, x :: xs, ys => by
    have hp : 2 ^ (x :: xs).length = 2 * 2 ^ xs.length := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    rw [List.cons_append, mle_ind_cons, mle_ind_append (a / 2) xs ys, hp, mle_ind_cons,
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← mul_assoc]
    congr 2
    unfold bitFactor
    rw [Nat.mod_mod_of_dvd a ⟨2 ^ xs.length, rfl⟩]

/-- `σ = Σ_i σ_i 2^{s_i}` from the chunk values, low chunk first. -/
def combine : List Nat → List Nat → Nat
  | w :: ws, s :: ss => s + 2 ^ w * combine ws ss
  | _, _ => 0

/-- The slices of the index point, one per chunk width, low chunk first. -/
def slices : List Nat → List R → List (List R)
  | [], _ => []
  | w :: ws, r => r.take w :: slices ws (r.drop w)

/-- `Π_i f_i(x_i)` over two lists in step. -/
def prodZip : List (Nat → R) → List (List R) → R
  | e :: es, x :: xs => mul (mle e x) (prodZip es xs)
  | _, _ => one

/-- **A pointer is the product of its chunks.** If chunk `i` (width `w_i`) is one-hot at
`σ_i`, then `Π_i ẽ_i(r_i) = eq(r, σ)` with `r_i` the slices of `r` and `σ = Σ_i σ_i 2^{s_i}`. -/
theorem pointer_product : ∀ (ws : List Nat) (es : List (Nat → R)) (σs : List Nat) (r : List R),
    es.length = ws.length → σs.length = ws.length → r.length = ws.sum →
    (∀ i, i < ws.length → σs.getD i 0 < 2 ^ ws.getD i 0 ∧
      ∀ j, j < 2 ^ ws.getD i 0 → (es.getD i (fun _ => zero)) j = ind (σs.getD i 0) j) →
    prodZip es (slices ws r) = mle (ind (combine ws σs)) r
  | [], es, σs, r, he, hs, hr, _ => by
    cases es <;> cases σs <;> simp at he hs
    have : r = [] := List.eq_nil_of_length_eq_zero (by simpa using hr)
    subst this
    rfl
  | w :: ws, e :: es, σ :: σs, r, he, hs, hr, hone => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at he hs
    have hr' : (r.drop w).length = ws.sum := by
      simp only [List.length_drop, hr, List.sum_cons]; omega
    have hw : (r.take w).length = w := by
      simp only [List.length_take, hr, List.sum_cons]; omega
    have h0 := hone 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    have ih := pointer_product ws es σs (r.drop w) he hs hr' (fun i hi => by
      have := hone (i + 1) (by simp; omega)
      simpa using this)
    show mul (mle e (r.take w)) (prodZip es (slices ws (r.drop w))) = _
    rw [ih, ← List.take_append_drop w r, mle_ind_append, List.take_append_drop, hw]
    congr 1
    · rw [mle_congr (r.take w) (fun j hj => h0.2 j (by rwa [hw] at hj))]
      show mle (ind σ) (r.take w) = mle (ind ((σ + 2 ^ w * combine ws σs) % 2 ^ w)) (r.take w)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0.1]
    · show mle (ind (combine ws σs)) (r.drop w) = mle (ind ((σ + 2 ^ w * combine ws σs) / 2 ^ w)) _
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt h0.1,
        Nat.zero_add]
  | w :: _, [], _, _, he, _, _, _ => by simp at he
  | w :: _, _ :: _, [], _, _, hs, _, _ => by simp at hs

end Product

/-! ## 3. The batched one-hot check (Lemma 4.2) -/

section Batched

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The mirror defect of slot `q` of row `u`: chunk `chunk q u` of width `width q`, read at
the slice `shift q .. shift q + width q` of the index point `r`. -/
def slotDefect (chunk : Nat → Nat → Nat → R) (width shift : Nat → Nat) (q u : Nat) (r : List R) : R :=
  mirrorDefect (chunk q u) ((r.drop (shift q)).take (width q))

/-- The batched mirror term of one host:
`Σ_q α_q Σ_u eq(τ, u) D_{q,u}(r) = Σ_u eq(τ, u) Σ_q α_q D_{q,u}(r)`. -/
def batchedMirror (chunk : Nat → Nat → Nat → R) (width shift : Nat → Nat) (Q : Nat)
    (r τ α : List R) : R :=
  linComb zero ((List.range Q).map (fun q => mle (fun u => slotDefect chunk width shift q u r) τ)) α

/-- A batched defect of one host, `Σ_q α_q Σ_u eq(τ, u) D_{q,u}(r)`, for any defects `D q u` of slot
`q` of row `u` at the index point `r`. `batchedMirror` is the one of `slotDefect`. -/
def batchedDefect (D : Nat → Nat → List R → R) (Q : Nat) (r τ α : List R) : R :=
  linComb zero ((List.range Q).map (fun q => mle (fun u => D q u r) τ)) α

/-- **A batched defect rejects.** If the defect of slot `q₀` of row `u₀ < 2^m` vanishes on at most
`X · |S|^(w-1)` of the points `r ∈ S^w`, the batched defect vanishes on at most
`(X + m + Q) · |S|^(n-1)` of the tuples `(r, τ, α) ∈ S^(w + m + Q)`, whatever the other slots and
rows hold. -/
theorem batched_defect_rejects (S : List R) (hS : S.Nodup) (D : Nat → Nat → List R → R)
    (w m Q q₀ u₀ X : Nat) (hq : q₀ < Q) (hu : u₀ < 2 ^ m)
    (hA : ((tuples S w).filter (fun r => decide (D q₀ u₀ r = zero))).length * S.length
      ≤ X * S.length ^ w) :
    ((tuples S (w + (m + Q))).filter (fun z => decide
        (batchedDefect D Q (z.take w) ((z.drop w).take m) ((z.drop w).drop m)
          = zero))).length * S.length
      ≤ (X + (m + Q)) * S.length ^ (w + (m + Q)) := by
  have h := count_compose S w (m + Q) X (m + Q)
    (fun r => decide (D q₀ u₀ r = zero))
    (fun z => decide (batchedDefect D Q (z.take w) ((z.drop w).take m)
      ((z.drop w).drop m) = zero)) hA (fun r hr hAr => by
    have hl := tuples_length S w r hr
    have hne : D q₀ u₀ r ≠ zero := fun h0 => by
      rw [decide_eq_true h0] at hAr; exact absurd hAr (by decide)
    have hcongr : (tuples S (m + Q)).filter (fun s => decide (batchedDefect D Q
          ((r ++ s).take w) (((r ++ s).drop w).take m) (((r ++ s).drop w).drop m) = zero))
        = (tuples S (m + Q)).filter (fun s => decide (batchedDefect D Q r
          (s.take m) (s.drop m) = zero)) := by
      apply List.filter_congr
      intro s _
      rw [← hl, List.take_left, List.drop_left]
    rw [hcongr]
    -- stage 2: the bad slot's row sum at `τ`
    have hB := count_compose S m Q m Q
      (fun τ => decide (mle (fun u => D q₀ u r) τ = zero))
      (fun s => decide (batchedDefect D Q r (s.take m) (s.drop m) = zero))
      (mle_zero_count S hS _ m ⟨u₀, hu, hne⟩) (fun τ hτ hAτ => by
        have hlτ := tuples_length S m τ hτ
        have hcτ : (tuples S Q).filter (fun s => decide (batchedDefect D Q r
              ((τ ++ s).take m) ((τ ++ s).drop m) = zero))
            = (tuples S Q).filter (fun α => decide (batchedDefect D Q r τ α = zero)) := by
          apply List.filter_congr
          intro s _
          rw [← hlτ, List.take_left, List.drop_left]
        rw [hcτ]
        -- stage 3: the slot weights `α`
        have hne' : mle (fun u => D q₀ u r) τ ≠ zero := fun h0 => by
          rw [decide_eq_true h0] at hAτ; exact absurd hAτ (by decide)
        have hlen : ((List.range Q).map (fun q => mle (fun u => D q u r) τ)).length
            = Q := by simp
        have hlin := lin_zero_count S hS
          ((List.range Q).map (fun q => mle (fun u => D q u r) τ))
          ⟨_, List.mem_map.mpr ⟨q₀, List.mem_range.mpr hq, rfl⟩, hne'⟩
        rw [hlen] at hlin
        exact hlin)
    exact hB)
  exact h

variable (h2 : Char2 R)
include h2

/-- The mirror defect of a chunk that is not one-hot vanishes on at most `2 w_{q₀} · |S|^(w-1)` of
the index points `r ∈ S^w`. -/
theorem slotDefect_count (S : List R) (hS : S.Nodup) (chunk : Nat → Nat → Nat → R)
    (width shift : Nat → Nat) (w q₀ u₀ : Nat)
    (hslice : shift q₀ + width q₀ ≤ w) (hbad : ¬ OneHot (chunk q₀ u₀) (width q₀)) :
    ((tuples S w).filter (fun r => decide (slotDefect chunk width shift q₀ u₀ r = zero))).length
      * S.length ≤ 2 * width q₀ * S.length ^ w := by
  obtain ⟨c, hc⟩ : ∃ c, w = shift q₀ + (width q₀ + c) := ⟨w - shift q₀ - width q₀, by omega⟩
  rw [hc]
  exact count_slice S (shift q₀) (width q₀) c (2 * width q₀)
    (fun x => decide (mirrorDefect (chunk q₀ u₀) x = zero))
    (mirror_rejects h2 S hS (chunk q₀ u₀) (width q₀) hbad)

/-- **Batched one-hot check (Lemma 4.2, characteristic 2).** If chunk `q₀` of row `u₀ < 2^m`
is not one-hot, the batched mirror term vanishes on at most `(2 w_{q₀} + m + Q) · |S|^(n-1)`
of the challenge tuples `(r, τ, α) ∈ S^(w + m + Q)`. -/
theorem batched_onehot_rejects (S : List R) (hS : S.Nodup) (chunk : Nat → Nat → Nat → R)
    (width shift : Nat → Nat) (w m Q q₀ u₀ : Nat) (hq : q₀ < Q) (hu : u₀ < 2 ^ m)
    (hslice : shift q₀ + width q₀ ≤ w) (hbad : ¬ OneHot (chunk q₀ u₀) (width q₀)) :
    ((tuples S (w + (m + Q))).filter (fun z => decide
        (batchedMirror chunk width shift Q (z.take w) ((z.drop w).take m) ((z.drop w).drop m)
          = zero))).length * S.length
      ≤ (2 * width q₀ + (m + Q)) * S.length ^ (w + (m + Q)) :=
  batched_defect_rejects S hS (slotDefect chunk width shift) w m Q q₀ u₀ (2 * width q₀) hq hu
    (slotDefect_count h2 S hS chunk width shift w q₀ u₀ hslice hbad)

end Batched

end Dsig.Piop.PointerLink
