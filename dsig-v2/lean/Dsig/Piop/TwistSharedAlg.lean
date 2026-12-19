-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistEndToEndChar2
import Dsig.Piop.TwistPorts
import Dsig.Piop.TwistWideDefects

/-!
# `Dsig.Piop.TwistSharedAlg` — algebra and counting for the one-address Twist with ports

Lemmas under the soundness of `dsig-twist/src/shared.rs` (`Dsig.Piop.TwistSharedSound`):

1. Counting. `affine_zero_count`: a nonzero affine form `a₀ + Σ g_i a_i` vanishes on at most
   `|S|^(n-1)` of the scalar tuples in `S^n`; `count_pad_left`, `count_pad_right`: a predicate
   that reads only part of a challenge tuple is counted on that part.
2. Multilinear extensions. `mle_ind`: the extension of the indicator of `a` is `eq(·, a)`;
   `mle_flip`: in characteristic 2, the extension at `1 + x` is the extension of the reversed
   table at `x`; `mle_mul_split`: a product of a table of the low and a table of the high
   variables extends to the product of their extensions.
3. The carry chain. `mle_chainEntry`: the chain of `Dsig.Piop.TwistPorts` with `f_i = eq(x_i, ·)`
   is the multilinear extension, in the address, of the chain with `f_i` the indicator of the
   address's digit, for any committed vectors; `rustFold_eq`: the Rust's left fold of a starting
   row through the digits' `[[A, 0], [P, Q]]` matrices is the row times the chain's entries, so it
   is linear in the row.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing
open Dsig.Piop.TwistPorts (Digit chainEntry vsum)

namespace Shared

/-- `ac_rfl` for the ring operations. -/
scoped instance addAssoc {R : Type} [LawfulCommRing R] : Std.Associative (add : R → R → R) := ⟨add_assoc⟩
scoped instance addComm {R : Type} [LawfulCommRing R] : Std.Commutative (add : R → R → R) := ⟨add_comm⟩
scoped instance mulAssoc {R : Type} [LawfulCommRing R] : Std.Associative (mul : R → R → R) := ⟨mul_assoc⟩
scoped instance mulComm {R : Type} [LawfulCommRing R] : Std.Commutative (mul : R → R → R) := ⟨mul_comm⟩

/-! ## 1. Counting -/

section Counting

variable {α : Type}

/-- A predicate that reads only the last `b` coordinates is counted on them. -/
theorem count_pad_left (S : List α) (a b Y : Nat) (B C : List α → Bool)
    (hB : ∀ p, p ∈ tuples S a → ∀ s, s ∈ tuples S b → B (p ++ s) = C s)
    (hC : ((tuples S b).filter C).length * S.length ≤ Y * S.length ^ b) :
    ((tuples S (a + b)).filter B).length * S.length ≤ Y * S.length ^ (a + b) := by
  have h0 : (tuples S a).filter (fun _ => false) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ _ h => by simp at h)
  have h := count_compose S a b 0 Y (fun _ => false) B (by rw [h0]; simp) (fun p hp _ => by
    have he : (tuples S b).filter (fun s => B (p ++ s)) = (tuples S b).filter C :=
      List.filter_congr (fun s hs => hB p hp s hs)
    rw [he]; exact hC)
  simpa using h

/-- A predicate that reads only the first `a` coordinates is counted on them. -/
theorem count_pad_right (S : List α) (a b X : Nat) (A B : List α → Bool)
    (hB : ∀ p, p ∈ tuples S a → ∀ s, s ∈ tuples S b → B (p ++ s) = A p)
    (hA : ((tuples S a).filter A).length * S.length ≤ X * S.length ^ a) :
    ((tuples S (a + b)).filter B).length * S.length ≤ X * S.length ^ (a + b) := by
  have h := count_compose S a b X 0 A B hA (fun p hp hAp => by
    have he : (tuples S b).filter (fun s => B (p ++ s)) = [] :=
      List.filter_eq_nil_iff.mpr (fun s hs h => by rw [hB p hp s hs, hAp] at h; exact absurd h (by decide))
    rw [he]; simp)
  simpa using h

/-- Counting is monotone in the predicate. -/
theorem count_mono (S : List α) (n X : Nat) (B C : List α → Bool)
    (h : ∀ u, u ∈ tuples S n → B u = true → C u = true)
    (hC : ((tuples S n).filter C).length * S.length ≤ X * S.length ^ n) :
    ((tuples S n).filter B).length * S.length ≤ X * S.length ^ n :=
  Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ h)) hC

/-- A larger numerator. -/
theorem count_weaken (S : List α) (n X Y : Nat) (B : List α → Bool) (hXY : X ≤ Y)
    (h : ((tuples S n).filter B).length * S.length ≤ X * S.length ^ n) :
    ((tuples S n).filter B).length * S.length ≤ Y * S.length ^ n :=
  Nat.le_trans h (Nat.mul_le_mul_right _ hXY)

theorem tuples_succ_filter_length (S : List α) (n : Nat) (B : List α → Bool) :
    ((tuples S (n + 1)).filter B).length
      = (S.map (fun r => ((tuples S n).filter (fun rs => B (r :: rs))).length)).sum := by
  show ((S.flatMap (fun r => (tuples S n).map (fun rs => r :: rs))).filter B).length = _
  rw [length_filter_flatMap]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [List.filter_map, List.length_map]
  rfl

theorem sum_mul_le (S : List α) (f : α → Nat) (c X : Nat) (h : ∀ r, r ∈ S → f r * c ≤ X) :
    (S.map f).sum * c ≤ S.length * X := by
  induction S with
  | nil => simp
  | cons a S ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun r hr => h r (List.mem_cons_of_mem a hr))
    omega

theorem sum_ite_count (S : List α) (P : α → Prop) [DecidablePred P] (T : Nat) :
    (S.map (fun r => if P r then T else 0)).sum = (S.filter (fun r => decide (P r))).length * T := by
  induction S with
  | nil => simp
  | cons a S ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    by_cases h : P a <;> simp [h, Nat.add_mul, Nat.add_comm]

end Counting

section Affine

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

theorem linComb_allZero (c : R) : ∀ (as gs : List R), (∀ a, a ∈ as → a = zero) → linComb c as gs = c
  | [], _, _ => by cases ‹List R› <;> rfl
  | _ :: _, [], _ => rfl
  | a :: as, g :: gs, h => by
    show linComb (add c (mul g a)) as gs = c
    rw [h a List.mem_cons_self, LawfulCommRing.mul_zero, add_zero]
    exact linComb_allZero c as gs (fun b hb => h b (List.mem_cons_of_mem a hb))

/-- **A nonzero affine form vanishes on at most `|S|^(n-1)` scalar tuples.** -/
theorem affine_zero_count (S : List R) (hS : S.Nodup) : ∀ (as : List R) (a₀ : R),
    (∃ a, a ∈ as ∧ a ≠ zero) →
    ((tuples S as.length).filter (fun gs => decide (linComb a₀ as gs = zero))).length * S.length
      ≤ S.length ^ as.length
  | [], _, ⟨_, h, _⟩ => absurd h (List.not_mem_nil)
  | a :: as, a₀, hne => by
    rw [List.length_cons, tuples_succ_filter_length]
    by_cases hrest : ∃ b, b ∈ as ∧ b ≠ zero
    · have hb : ∀ r, r ∈ S → ((tuples S as.length).filter
          (fun rs => decide (linComb a₀ (a :: as) (r :: rs) = zero))).length * S.length
            ≤ S.length ^ as.length := fun r _ =>
        affine_zero_count S hS as (add a₀ (mul r a)) hrest
      have hsum := sum_mul_le S (fun r => ((tuples S as.length).filter
          (fun rs => decide (linComb a₀ (a :: as) (r :: rs) = zero))).length) S.length
        (S.length ^ as.length) hb
      calc _ ≤ S.length * S.length ^ as.length := hsum
        _ = S.length ^ (as.length + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    · have hz : ∀ b, b ∈ as → b = zero := fun b hb =>
        Classical.byContradiction (fun h => hrest ⟨b, hb, h⟩)
      have ha : a ≠ zero := by
        obtain ⟨b, hb, hb0⟩ := hne
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hb0
        · exact absurd (hz b hb') hb0
      have hterm : ∀ r, ((tuples S as.length).filter
          (fun rs => decide (linComb a₀ (a :: as) (r :: rs) = zero))).length
            = if add a₀ (mul r a) = zero then (tuples S as.length).length else 0 := by
        intro r
        have he : ∀ rs, linComb a₀ (a :: as) (r :: rs) = add a₀ (mul r a) := fun rs =>
          linComb_allZero _ as rs hz
        simp only [he]
        by_cases h0 : add a₀ (mul r a) = zero
        · simp [h0]
        · simp [h0]
      simp only [hterm]
      have hone : (S.filter (fun r => decide (add a₀ (mul r a) = zero))).length ≤ 1 := by
        have h := linLive_flip S hS [a] [] a₀ (by simp) (by simp [linLive, ha])
        have he : S.filter (fun g => linLive a₀ [a] ([] ++ [g]))
            = S.filter (fun r => decide (add a₀ (mul r a) = zero)) :=
          List.filter_congr (fun g _ => by simp [linLive])
        rw [he] at h; exact h
      have hsum := sum_ite_count S (fun r => add a₀ (mul r a) = zero) (tuples S as.length).length
      rw [hsum]
      have htl := tuples_length_le S as.length
      calc (S.filter (fun r => decide (add a₀ (mul r a) = zero))).length * (tuples S as.length).length
            * S.length
          ≤ 1 * S.length ^ as.length * S.length :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hone htl)
        _ = S.length ^ (as.length + 1) := by rw [Nat.one_mul, Nat.pow_succ]

end Affine

/-! ## 2. Multilinear extensions -/

section Mle

variable {R : Type} [LawfulCommRing R]

theorem vsum_eq_sumTo (g : Nat → R) : ∀ n, vsum g n = sumTo g n
  | 0 => rfl
  | n + 1 => by
    show add (vsum g n) (g n) = add (sumTo g n) (g n)
    rw [vsum_eq_sumTo g n]

theorem sumTo_single (g : Nat → R) (a : Nat) (h : ∀ v, v ≠ a → g v = zero) (n : Nat) (ha : a < n) :
    sumTo g n = g a := by
  rw [← vsum_eq_sumTo]; exact TwistPorts.vsum_single g a h n ha

theorem sumTo_scale (c : R) (g : Nat → R) : ∀ n, sumTo (fun v => mul c (g v)) n = mul c (sumTo g n)
  | 0 => (LawfulCommRing.mul_zero c).symm
  | n + 1 => by
    show add (sumTo _ n) (mul c (g n)) = mul c (add (sumTo g n) (g n))
    rw [sumTo_scale c g n, left_distrib]

theorem sumTo_scale_right (c : R) (g : Nat → R) (n : Nat) :
    sumTo (fun v => mul (g v) c) n = mul (sumTo g n) c := by
  rw [mul_comm, ← sumTo_scale]
  exact sumTo_congr n (fun v _ => mul_comm _ _)

theorem sumTo_swap (F : Nat → Nat → R) : ∀ m n,
    sumTo (fun i => sumTo (fun j => F i j) n) m = sumTo (fun j => sumTo (fun i => F i j) m) n
  | 0, n => (sumTo_eq_zero n (fun _ _ => rfl)).symm
  | m + 1, n => by
    show add (sumTo _ m) (sumTo (fun j => F m j) n) = _
    rw [sumTo_swap F m n, ← sumTo_add]
    rfl

theorem sumTo_split (f : Nat → R) (a : Nat) : ∀ b, sumTo f (a + b) = add (sumTo f a) (sumTo (fun i => f (a + i)) b)
  | 0 => (add_zero _).symm
  | b + 1 => by
    show add (sumTo f (a + b)) (f (a + b)) = add (sumTo f a) (add (sumTo (fun i => f (a + i)) b) (f (a + b)))
    rw [sumTo_split f a b, add_assoc]

/-- **The extension of an indicator is `eq`.** -/
theorem mle_ind (xs : List R) (a : Nat) (ha : a < 2 ^ xs.length) :
    mle (fun k => bitVal (decide (k = a))) xs = eqTab xs a := by
  rw [← sum_eq_mul_eq_mle]
  rw [sumTo_single _ a (fun v hv => by simp [bitVal, hv, LawfulCommRing.mul_zero]) _ ha]
  simp [bitVal, mul_one]

/-- Bind the low variables to `xs` and the high ones to `ys`: a product of a table of the low
and a table of the high variables. -/
theorem mle_mul_split (xs ys : List R) (f g : Nat → R) :
    mle (fun k => mul (f (k % 2 ^ xs.length)) (g (k / 2 ^ xs.length))) (xs ++ ys)
      = mul (mle f xs) (mle g ys) := by
  rw [mle_append]
  have hin : ∀ hi, mle (fun lo => mul (f ((lo + 2 ^ xs.length * hi) % 2 ^ xs.length))
        (g ((lo + 2 ^ xs.length * hi) / 2 ^ xs.length))) xs = mul (mle f xs) (g hi) := by
    intro hi
    rw [← mle_scale_right]
    apply mle_congr
    intro lo hlo
    have hpos : 0 < 2 ^ xs.length := Nat.two_pow_pos _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo, Nat.add_mul_div_left _ _ hpos,
      Nat.div_eq_of_lt hlo, Nat.zero_add]
  simp only [hin]
  exact mle_scale _ _ _

theorem foldLow_flip (h2 : Char2 R) (v : Nat → R) (r : R) (j : Nat) :
    foldLow v (add one r) j = add (v (2 * j + 1)) (mul r (sub (v (2 * j)) (v (2 * j + 1)))) := by
  unfold foldLow
  rw [sub_char2 h2, sub_char2 h2, right_distrib, one_mul, ← add_assoc,
    add_comm (v (2 * j + 1)) (v (2 * j)), add_cancel_left_char2 h2]

/-- **The extension at the flipped point.** In characteristic 2, `v~(1 + x) = v'~(x)` with `v'`
the table read backwards. -/
theorem mle_flip (h2 : Char2 R) : ∀ (xs : List R) (v : Nat → R),
    mle v (xs.map (add one)) = mle (fun k => v (2 ^ xs.length - 1 - k)) xs
  | [], v => rfl
  | r :: rs, v => by
    show mle (foldLow v (add one r)) (rs.map (add one))
      = mle (foldLow (fun k => v (2 ^ (rs.length + 1) - 1 - k)) r) rs
    rw [mle_flip h2 rs]
    apply mle_congr
    intro k hk
    rw [foldLow_flip h2]
    have hp : 2 ^ (rs.length + 1) = 2 * 2 ^ rs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    show _ = add (v (2 ^ (rs.length + 1) - 1 - 2 * k))
      (mul r (sub (v (2 ^ (rs.length + 1) - 1 - (2 * k + 1))) (v (2 ^ (rs.length + 1) - 1 - 2 * k))))
    have a1 : 2 * (2 ^ rs.length - 1 - k) + 1 = 2 ^ (rs.length + 1) - 1 - 2 * k := by omega
    have a2 : 2 * (2 ^ rs.length - 1 - k) = 2 ^ (rs.length + 1) - 1 - (2 * k + 1) := by omega
    rw [a1, a2]

end Mle

/-! ## 3. The carry chain -/

section Chain

variable {R : Type} [LawfulCommRing R]

/-- The digits of a port at an address point `x` (low digit first): digit `i` has width
`ws[i]`, offset digit `ls i`, committed vector `es i` and `f_i = eq(x_i, ·)`, `x_i` its
coordinates of `x`. -/
def digsX : List Nat → (Nat → Nat) → (Nat → Nat → R) → List R → List (Digit R)
  | [], _, _, _ => []
  | w :: ws, ls, es, x =>
    ⟨w, ls 0, es 0, eqTab (x.take w)⟩ :: digsX ws (fun i => ls (i + 1)) (fun i => es (i + 1)) (x.drop w)

/-- The same digits at a Boolean address `k`: `f_i` the indicator of digit `i` of `k`. -/
def digsB : List Nat → (Nat → Nat) → (Nat → Nat → R) → Nat → List (Digit R)
  | [], _, _, _ => []
  | w :: ws, ls, es, k =>
    ⟨w, ls 0, es 0, fun v => bitVal (decide (v = k % 2 ^ w))⟩
      :: digsB ws (fun i => ls (i + 1)) (fun i => es (i + 1)) (k / 2 ^ w)

/-- The `[c][m]` entry of a digit is the extension of its Boolean entries. -/
theorem mle_entry (w l : Nat) (e : Nat → R) (xs : List R) (hx : xs.length = w) (c m : Nat) :
    mle (fun k => Digit.entry (⟨w, l, e, fun v => bitVal (decide (v = k % 2 ^ w))⟩ : Digit R) c m) xs
      = Digit.entry (⟨w, l, e, eqTab xs⟩ : Digit R) c m := by
  unfold Digit.entry
  simp only [vsum_eq_sumTo]
  rw [mle_sumTo]
  apply sumTo_congr
  intro v _
  by_cases hc : (v + l + c) / 2 ^ w = m
  · simp only [hc, ↓reduceIte]
    rw [mle_scale]
    congr 1
    have hlt : (v + l + c) % 2 ^ w < 2 ^ xs.length := by rw [hx]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [← mle_ind xs _ hlt]
    apply mle_congr
    intro k hk
    rw [hx] at hk
    rw [Nat.mod_eq_of_lt hk]
    simp only [bitVal]
    by_cases h : (v + l + c) % 2 ^ w = k
    · simp [h]
    · simp [h, Ne.symm h]
  · simp only [hc, ↓reduceIte]
    exact mle_const zero xs

/-- **The chain at a point is the extension of the chain at Boolean addresses**, for any
committed vectors and offsets. -/
theorem mle_chainEntry : ∀ (ws : List Nat) (ls : Nat → Nat) (es : Nat → Nat → R) (x : List R),
    x.length = ws.sum → ∀ c b,
    mle (fun k => chainEntry (digsB ws ls es k) c b) x = chainEntry (digsX ws ls es x) c b
  | [], ls, es, x, hx, c, b => by
    have : x = [] := List.eq_nil_of_length_eq_zero hx
    subst this
    rfl
  | w :: ws, ls, es, x, hx, c, b => by
    have hxl : (x.take w).length = w := by
      rw [List.length_take]; simp only [List.sum_cons] at hx; omega
    have hxr : (x.drop w).length = ws.sum := by
      rw [List.length_drop]; simp only [List.sum_cons] at hx; omega
    have hsplit : x = x.take w ++ x.drop w := (List.take_append_drop w x).symm
    have ih := fun c' => mle_chainEntry ws (fun i => ls (i + 1)) (fun i => es (i + 1)) (x.drop w) hxr c' b
    show mle (fun k => add (mul (Digit.entry _ c 0) (chainEntry (digsB ws _ _ (k / 2 ^ w)) 0 b))
        (mul (Digit.entry _ c 1) (chainEntry (digsB ws _ _ (k / 2 ^ w)) 1 b))) x
      = add (mul (Digit.entry _ c 0) (chainEntry (digsX ws _ _ (x.drop w)) 0 b))
        (mul (Digit.entry _ c 1) (chainEntry (digsX ws _ _ (x.drop w)) 1 b))
    rw [mle_add, hsplit]
    have hsp := fun (m : Nat) => mle_mul_split (x.take w) (x.drop w)
      (fun lo => Digit.entry (⟨w, ls 0, es 0, fun v => bitVal (decide (v = lo % 2 ^ w))⟩ : Digit R) c m)
      (fun hi => chainEntry (digsB ws (fun i => ls (i + 1)) (fun i => es (i + 1)) hi) m b)
    rw [hxl] at hsp
    have hfix : ∀ m, mle (fun k => mul (Digit.entry (⟨w, ls 0, es 0, fun v => bitVal (decide (v = k % 2 ^ w))⟩ : Digit R) c m)
          (chainEntry (digsB ws (fun i => ls (i + 1)) (fun i => es (i + 1)) (k / 2 ^ w)) m b)) (x.take w ++ x.drop w)
        = mul (Digit.entry (⟨w, ls 0, es 0, eqTab (x.take w)⟩ : Digit R) c m)
            (chainEntry (digsX ws (fun i => ls (i + 1)) (fun i => es (i + 1)) (x.drop w)) m b) := by
      intro m
      have h := hsp m
      simp only [Nat.mod_mod] at h
      rw [h, ih m]
      congr 1
      have := mle_entry w (ls 0) (es 0) (x.take w) hxl c m
      rw [← this]
    rw [hfix 0, hfix 1, ← hsplit]

/-- The Rust's left fold of a starting row `(s0, s1)` through matrices `[[A, 0], [P, Q]]`. -/
def rustFold : R × R → List (R × R × R) → R × R
  | s, [] => s
  | (s0, s1), (A, P, Q) :: ms => rustFold (add (mul s0 A) (mul s1 P), mul s1 Q) ms

/-- The matrices of a list of digits, `(A, P, Q) = ([0][0], [1][0], [1][1])`. -/
def mats (Ds : List (Digit R)) : List (R × R × R) :=
  Ds.map (fun D => (D.entry 0 0, D.entry 1 0, D.entry 1 1))

/-- **The Rust fold is the row times the chain.** On digits whose `[0][1]` entry vanishes (offset
zero), the fold of `(s0, s1)` is `(s0 Λ[0][0] + s1 Λ[1][0], s0 Λ[0][1] + s1 Λ[1][1])` for
`Λ` the product of the digits' matrices. -/
theorem rustFold_eq : ∀ (Ds : List (Digit R)), (∀ D, D ∈ Ds → D.entry 0 1 = zero) → ∀ (s0 s1 : R),
    rustFold (s0, s1) (mats Ds)
      = (add (mul s0 (chainEntry Ds 0 0)) (mul s1 (chainEntry Ds 1 0)),
         add (mul s0 (chainEntry Ds 0 1)) (mul s1 (chainEntry Ds 1 1)))
  | [], _, s0, s1 => by
    show (s0, s1) = (add (mul s0 (if 0 = 0 then one else zero)) (mul s1 (if 1 = 0 then one else zero)),
      add (mul s0 (if 0 = 1 then one else zero)) (mul s1 (if 1 = 1 then one else zero)))
    simp only [↓reduceIte, Nat.one_ne_zero, Nat.zero_ne_one, mul_one, LawfulCommRing.mul_zero, add_zero, zero_add]
  | D :: Ds, h, s0, s1 => by
    have h01 : D.entry 0 1 = zero := h D List.mem_cons_self
    have ih := rustFold_eq Ds (fun D' hD' => h D' (List.mem_cons_of_mem _ hD'))
    show rustFold (add (mul s0 (D.entry 0 0)) (mul s1 (D.entry 1 0)), mul s1 (D.entry 1 1)) (mats Ds) = _
    rw [ih]
    simp only [chainEntry, h01, LawfulCommRing.zero_mul, add_zero, left_distrib, LawfulCommRing.mul_assoc,
      right_distrib, add_assoc]

end Chain


/-! ## 4. Hotwire's mirror test -/

section Mirror

/-- `mirror_rhs`: the Rust fold `acc · h · (1 + h)` from one, `Π_h h (1 + h)`. -/
def mirrorRhs {R : Type} [LawfulCommRing R] (x : List R) : R :=
  x.foldl (fun acc h => mul (mul acc h) (add one h)) one

section MirrorRing

variable {R : Type} [LawfulCommRing R]

theorem foldl_mirror (c : R) : ∀ x : List R,
    x.foldl (fun acc h => mul (mul acc h) (add one h)) c = mul c (mirrorRhs x)
  | [] => (mul_one c).symm
  | h :: x => by
    show x.foldl _ (mul (mul c h) (add one h)) = mul c (x.foldl _ (mul (mul one h) (add one h)))
    rw [foldl_mirror _ x, foldl_mirror (mul (mul one h) (add one h)) x, one_mul]
    ac_rfl

theorem mirrorRhs_cons (r : R) (x : List R) :
    mirrorRhs (r :: x) = mul (mul r (add one r)) (mirrorRhs x) := by
  show x.foldl _ (mul (mul one r) (add one r)) = _
  rw [foldl_mirror, one_mul]

/-- The mirror test's defect on a vector `a` at `m`: `ã(m) ã(1 + m) + Π_h m_h (1 + m_h)`, zero
for every `m` (in characteristic 2) exactly when `a` is a unit vector. -/
def mirDef (a : Nat → R) (m : List R) : R :=
  add (mul (mle a m) (mle a (m.map (add one)))) (mirrorRhs m)

theorem quad_ring (B D1 C D2 r P : R) :
    add (mul (add B (mul r D1)) (add C (mul r D2))) (mul (mul r (add one r)) P)
      = add (mul B C) (mul r (add (add (add (mul B D2) (mul D1 C)) P) (mul r (add (mul D1 D2) P)))) := by
  simp only [left_distrib, right_distrib, one_mul, mul_one]
  ac_rfl

/-- The defect at `r :: m` as a quadratic in `r`, from the halves `b = a (2 ·)` and `c = a (2 · + 1)`. -/
theorem mirDef_cons (h2 : Char2 R) (a : Nat → R) (r : R) (m : List R) :
    mirDef a (r :: m)
      = add (mul (mle (fun k => a (2 * k)) m) (mle (fun k => a (2 * k + 1)) (m.map (add one))))
          (mul r (add (add (add (mul (mle (fun k => a (2 * k)) m)
              (sub (mle (fun k => a (2 * k)) (m.map (add one))) (mle (fun k => a (2 * k + 1)) (m.map (add one)))))
            (mul (sub (mle (fun k => a (2 * k + 1)) m) (mle (fun k => a (2 * k)) m))
              (mle (fun k => a (2 * k + 1)) (m.map (add one))))) (mirrorRhs m))
            (mul r (add (mul (sub (mle (fun k => a (2 * k + 1)) m) (mle (fun k => a (2 * k)) m))
              (sub (mle (fun k => a (2 * k)) (m.map (add one))) (mle (fun k => a (2 * k + 1)) (m.map (add one)))))
              (mirrorRhs m))))) := by
  have h1 : mle a (r :: m) = add (mle (fun k => a (2 * k)) m)
      (mul r (sub (mle (fun k => a (2 * k + 1)) m) (mle (fun k => a (2 * k)) m))) := by
    show mle (foldLow a r) m = _
    unfold foldLow
    rw [mle_add, mle_scale, mle_sub]
  have h2' : mle a ((r :: m).map (add one)) = add (mle (fun k => a (2 * k + 1)) (m.map (add one)))
      (mul r (sub (mle (fun k => a (2 * k)) (m.map (add one))) (mle (fun k => a (2 * k + 1)) (m.map (add one))))) := by
    show mle (foldLow a (add one r)) (m.map (add one)) = _
    have : foldLow a (add one r) = fun j => add (a (2 * j + 1)) (mul r (sub (a (2 * j)) (a (2 * j + 1)))) :=
      funext (foldLow_flip h2 a r)
    rw [this, mle_add, mle_scale, mle_sub]
  unfold mirDef
  rw [h1, h2', mirrorRhs_cons, quad_ring]

end MirrorRing

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- A nonzero quadratic has at most two roots in a list without repeats. -/
theorem quad_roots_le_two (S : List R) (hS : S.Nodup) (α β γ : R) (h : ¬ (α = zero ∧ β = zero ∧ γ = zero)) :
    (S.filter (fun r => decide (add α (mul r (add β (mul r γ))) = zero))).length ≤ 2 := by
  have hz := schwartzZippel_roots_le_deg 2 ⟨[α, β, γ]⟩ S hS (by simp) (by
    apply Classical.byContradiction
    intro hno
    apply h
    refine ⟨?_, ?_, ?_⟩ <;> apply Classical.byContradiction <;> intro hne <;> apply hno <;>
      exact ⟨_, by simp, hne⟩)
  have he : S.filter (fun r => decide (add α (mul r (add β (mul r γ))) = zero))
      = S.filter (fun r => decide ((⟨[α, β, γ]⟩ : UniPoly R).eval r = zero)) := by
    apply List.filter_congr
    intro r _
    show decide (add α (mul r (add β (mul r γ))) = zero)
      = decide (add α (mul r (add β (mul r (add γ (mul r zero))))) = zero)
    rw [LawfulCommRing.mul_zero, add_zero]
  rw [he]; exact hz

theorem sum_map_const_nat {α : Type} (S : List α) (c : Nat) : (S.map (fun _ => c)).sum = S.length * c := by
  induction S with
  | nil => simp
  | cons a S ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]; omega

theorem sum_le_sum_nat {α : Type} (T : List α) (f g : α → Nat) (h : ∀ m, m ∈ T → f m ≤ g m) :
    (T.map f).sum ≤ (T.map g).sum := by
  induction T with
  | nil => simp
  | cons a T ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun m hm => h m (List.mem_cons_of_mem a hm)))

theorem length_filter_or_le {α : Type} (T : List α) (p q : α → Bool) :
    (T.filter (fun m => p m || q m)).length ≤ (T.filter p).length + (T.filter q).length := by
  induction T with
  | nil => simp
  | cons a T ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp <;> omega

theorem sum_map_add_nat {α : Type} (S : List α) (f g : α → Nat) :
    (S.map (fun r => f r + g r)).sum = (S.map f).sum + (S.map g).sum := by
  induction S with
  | nil => rfl
  | cons a S ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Counting pairs either way round. -/
theorem sum_filter_swap {α β : Type} (S : List α) (T : List β) (Q : α → β → Bool) :
    (S.map (fun r => (T.filter (fun m => Q r m)).length)).sum
      = (T.map (fun m => (S.filter (fun r => Q r m)).length)).sum := by
  induction T with
  | nil => simp [sum_map_const_nat]
  | cons t T ih =>
    have e : ∀ r, ((t :: T).filter (fun m => Q r m)).length
        = (if Q r t = true then 1 else 0) + (T.filter (fun m => Q r m)).length := by
      intro r; simp only [List.filter_cons]; split <;> simp_all <;> omega
    simp only [e, sum_map_add_nat, ih, List.map_cons, List.sum_cons]
    rw [sum_ite_count S (fun r => Q r t = true) 1, Nat.mul_one]
    simp

/-- Per point `m'` at most two `r`, except on the points of a bad set, which count `|S|` each. -/
theorem count_cons_le (S : List R) (w : Nat) (Q : List R → Bool) (bad : List R → Bool)
    (h : ∀ m, m ∈ tuples S w → bad m = false → (S.filter (fun r => Q (r :: m))).length ≤ 2) :
    ((tuples S (w + 1)).filter Q).length
      ≤ 2 * S.length ^ w + S.length * ((tuples S w).filter bad).length := by
  rw [tuples_succ_filter_length, sum_filter_swap S (tuples S w) (fun r m => Q (r :: m))]
  have hb : ∀ m, m ∈ tuples S w → (S.filter (fun r => Q (r :: m))).length
      ≤ 2 + (if bad m = true then S.length else 0) := by
    intro m hm
    cases hbm : bad m
    · simpa using h m hm hbm
    · simp only [↓reduceIte]
      have := List.length_filter_le (fun r => Q (r :: m)) S
      omega
  have hle : ((tuples S w).map (fun m => (S.filter (fun r => Q (r :: m))).length)).sum
      ≤ ((tuples S w).map (fun m => 2 + (if bad m = true then S.length else 0))).sum := by
    exact sum_le_sum_nat _ _ _ hb
  rw [sum_map_add_nat, sum_ite_count] at hle
  have htl := tuples_length_le S w
  have h2 : ((tuples S w).map (fun _ => 2)).sum = 2 * (tuples S w).length := by
    rw [sum_map_const_nat, Nat.mul_comm]
  rw [h2] at hle
  have : (List.filter (fun m => decide (bad m = true)) (tuples S w)) = (tuples S w).filter bad := by
    simp
  rw [this] at hle
  calc _ ≤ 2 * (tuples S w).length + ((tuples S w).filter bad).length * S.length := hle
    _ ≤ 2 * S.length ^ w + S.length * ((tuples S w).filter bad).length := by
      rw [Nat.mul_comm (List.length _) S.length]
      have := Nat.mul_le_mul_left 2 htl
      omega

/-- A table vanishing below `2^n` extends to zero. -/
theorem mle_zero_of (v : Nat → R) (xs : List R) (h : ∀ x, x < 2 ^ xs.length → v x = zero) : mle v xs = zero := by
  rw [mle_congr xs h]; exact mle_const zero xs

theorem tuples_mem_length {α : Type} (S : List α) (n : Nat) (m : List α) (hm : m ∈ tuples S n) : m.length = n :=
  tuples_length S n m hm

/-- **Hotwire's mirror test (Lemma 4.1) in characteristic 2.** A vector `a` of `0/1` entries on
`2^w` positions that is not a unit vector has a mirror defect `ã(m) ã(1 + m) + Π m_h (1 + m_h)`
vanishing on at most `2 w |S|^(w-1)` of the points `m ∈ S^w`. -/
theorem mirror_zero_count (h2 : Char2 R) (S : List R) (hS : S.Nodup) : ∀ (w : Nat) (a : Nat → R),
    (∀ v, v < 2 ^ w → a v = zero ∨ a v = one) → ¬ IsUnitVector a (2 ^ w) →
    ((tuples S w).filter (fun m => decide (mirDef a m = zero))).length * S.length
      ≤ 2 * w * S.length ^ w
  | 0, a, h01, hnu => by
    have ha0 : a 0 = zero := by
      rcases h01 0 (by decide) with h | h
      · exact h
      · exact absurd ⟨0, by decide, fun k hk => by
          have : k = 0 := by omega
          subst this; simp [h]⟩ hnu
    have he : (tuples S 0).filter (fun m => decide (mirDef a m = zero)) = [] := by
      show [[]].filter _ = []
      simp only [List.filter_cons, List.filter_nil]
      have : mirDef a [] = one := by
        show add (mul (a 0) (a 0)) one = one
        rw [ha0, LawfulCommRing.mul_zero, zero_add]
      rw [this]
      simp [Ne.symm LawfulIntegralDomain.zero_ne_one]
    rw [he]; simp
  | w + 1, a, h01, hnu => by
    let b : Nat → R := fun k => a (2 * k)
    let c : Nat → R := fun k => a (2 * k + 1)
    have hb01 : ∀ v, v < 2 ^ w → b v = zero ∨ b v = one := fun v hv => h01 _ (by rw [Nat.pow_succ]; omega)
    have hc01 : ∀ v, v < 2 ^ w → c v = zero ∨ c v = one := fun v hv => h01 _ (by rw [Nat.pow_succ]; omega)
    -- The coefficients of the quadratic in the first coordinate.
    let α : List R → R := fun m => mul (mle b m) (mle c (m.map (add one)))
    let β : List R → R := fun m => add (add (mul (mle b m) (sub (mle b (m.map (add one))) (mle c (m.map (add one)))))
      (mul (sub (mle c m) (mle b m)) (mle c (m.map (add one))))) (mirrorRhs m)
    let γ : List R → R := fun m => add (mul (sub (mle c m) (mle b m))
      (sub (mle b (m.map (add one))) (mle c (m.map (add one))))) (mirrorRhs m)
    have hcons : ∀ r m, mirDef a (r :: m) = add (α m) (mul r (add (β m) (mul r (γ m)))) :=
      fun r m => mirDef_cons h2 a r m
    let bad : List R → Bool := fun m => decide (α m = zero ∧ β m = zero ∧ γ m = zero)
    have hcount := count_cons_le S w (fun m => decide (mirDef a m = zero)) bad (fun m _ hbm => by
      have hq := quad_roots_le_two S hS (α m) (β m) (γ m) (of_decide_eq_false hbm)
      have he : S.filter (fun r => decide (mirDef a (r :: m) = zero))
          = S.filter (fun r => decide (add (α m) (mul r (add (β m) (mul r (γ m)))) = zero)) :=
        List.filter_congr (fun r _ => by rw [hcons])
      rw [he]; exact hq)
    -- The bad points.
    have hbad : ((tuples S w).filter bad).length * S.length ≤ 2 * w * S.length ^ w := by
      by_cases hbz : ∀ x, x < 2 ^ w → b x = zero
      · -- `b = 0`: `β = mirDef c`, and `c` is not a unit vector.
        have hcnu : ¬ IsUnitVector c (2 ^ w) := by
          rintro ⟨k₀, hk₀, hu⟩
          apply hnu
          refine ⟨2 * k₀ + 1, by rw [Nat.pow_succ]; omega, fun v hv => ?_⟩
          obtain ⟨k, hk⟩ : ∃ k, v = 2 * k ∨ v = 2 * k + 1 := ⟨v / 2, by omega⟩
          rcases hk with rfl | rfl
          · rw [show a (2 * k) = b k from rfl, hbz k (by rw [Nat.pow_succ] at hv; omega)]
            simp only [show ¬ (2 * k = 2 * k₀ + 1) by omega, ↓reduceIte]
          · rw [show a (2 * k + 1) = c k from rfl, hu k (by rw [Nat.pow_succ] at hv; omega)]
            by_cases hk : k = k₀
            · simp [hk]
            · simp [hk, show ¬ (2 * k = 2 * k₀) by omega]
        have ih := mirror_zero_count h2 S hS w c hc01 hcnu
        refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun m hm hbm => ?_)))
          (Nat.le_trans ih (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_refl w))))
        obtain ⟨_, hβ, _⟩ := of_decide_eq_true hbm
        have hml := tuples_mem_length S w m hm
        have hB : mle b m = zero := mle_zero_of b m (fun x hx => hbz x (by rw [hml] at hx; exact hx))
        have hB' : mle b (m.map (add one)) = zero :=
          mle_zero_of b _ (fun x hx => hbz x (by rw [List.length_map, hml] at hx; exact hx))
        apply decide_eq_true
        have : β m = mirDef c m := by
          simp only [β, mirDef, hB, hB', LawfulCommRing.zero_mul, zero_add, sub_zero]
        rw [← this]; exact hβ
      · by_cases hcz : ∀ x, x < 2 ^ w → c x = zero
        · -- `c = 0`: `β = mirDef b`, and `b` is not a unit vector.
          have hbnu : ¬ IsUnitVector b (2 ^ w) := by
            rintro ⟨k₀, hk₀, hu⟩
            apply hnu
            refine ⟨2 * k₀, by rw [Nat.pow_succ]; omega, fun v hv => ?_⟩
            obtain ⟨k, hk⟩ : ∃ k, v = 2 * k ∨ v = 2 * k + 1 := ⟨v / 2, by omega⟩
            rcases hk with rfl | rfl
            · rw [show a (2 * k) = b k from rfl, hu k (by rw [Nat.pow_succ] at hv; omega)]
              by_cases hk : k = k₀
              · simp [hk]
              · simp [hk, show ¬ (k = k₀) from hk, show ¬ (2 * k = 2 * k₀) by omega]
            · rw [show a (2 * k + 1) = c k from rfl, hcz k (by rw [Nat.pow_succ] at hv; omega)]
              simp only [show ¬ (2 * k + 1 = 2 * k₀) by omega, ↓reduceIte]
          have ih := mirror_zero_count h2 S hS w b hb01 hbnu
          refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun m hm hbm => ?_)))
            (Nat.le_trans ih (Nat.le_refl _))
          obtain ⟨_, hβ, _⟩ := of_decide_eq_true hbm
          have hml := tuples_mem_length S w m hm
          have hC : mle c m = zero := mle_zero_of c m (fun x hx => hcz x (by rw [hml] at hx; exact hx))
          have hC' : mle c (m.map (add one)) = zero :=
            mle_zero_of c _ (fun x hx => hcz x (by rw [List.length_map, hml] at hx; exact hx))
          apply decide_eq_true
          have : β m = mirDef b m := by
            simp only [β, mirDef, hC, hC', LawfulCommRing.mul_zero, add_zero, sub_zero]
          rw [← this]; exact hβ
        · -- Both halves nonzero: `α = b~(m) c~(1 + m)` vanishes on few points.
          have hbne : ∃ x, x < 2 ^ w ∧ b x ≠ zero :=
            Classical.byContradiction (fun hno => hbz (fun x hx => Classical.byContradiction (fun h => hno ⟨x, hx, h⟩)))
          have hcne : ∃ x, x < 2 ^ w ∧ c x ≠ zero :=
            Classical.byContradiction (fun hno => hcz (fun x hx => Classical.byContradiction (fun h => hno ⟨x, hx, h⟩)))
          obtain ⟨x, hx, hcx⟩ := hcne
          have hrne : ∃ y, y < 2 ^ w ∧ c (2 ^ w - 1 - y) ≠ zero :=
            ⟨2 ^ w - 1 - x, by have := Nat.two_pow_pos w; omega, by rwa [show 2 ^ w - 1 - (2 ^ w - 1 - x) = x by omega]⟩
          have hzb := mle_zero_count S hS b w hbne
          have hzc := mle_zero_count S hS (fun k => c (2 ^ w - 1 - k)) w hrne
          have hsub : ∀ m, m ∈ tuples S w → bad m = true →
              (decide (mle b m = zero) || decide (mle (fun k => c (2 ^ w - 1 - k)) m = zero)) = true := by
            intro m hm hbm
            obtain ⟨hα, _, _⟩ := of_decide_eq_true hbm
            have hml := tuples_mem_length S w m hm
            have hflip : mle c (m.map (add one)) = mle (fun k => c (2 ^ w - 1 - k)) m := by
              rw [mle_flip h2, hml]
            rcases LawfulIntegralDomain.mul_eq_zero _ _ hα with h | h
            · simp [h]
            · rw [hflip] at h; simp [h]
          have hor : ((tuples S w).filter bad).length
              ≤ ((tuples S w).filter (fun m => decide (mle b m = zero))).length
                + ((tuples S w).filter (fun m => decide (mle (fun k => c (2 ^ w - 1 - k)) m = zero))).length := by
            refine Nat.le_trans (length_filter_mono _ _ _ hsub) ?_
            exact length_filter_or_le _ _ _
          calc ((tuples S w).filter bad).length * S.length
              ≤ (((tuples S w).filter (fun m => decide (mle b m = zero))).length
                + ((tuples S w).filter (fun m => decide (mle (fun k => c (2 ^ w - 1 - k)) m = zero))).length)
                  * S.length := Nat.mul_le_mul_right _ hor
            _ ≤ w * S.length ^ w + w * S.length ^ w := by rw [Nat.add_mul]; exact Nat.add_le_add hzb hzc
            _ = 2 * w * S.length ^ w := by rw [Nat.mul_assoc, Nat.two_mul]
    calc ((tuples S (w + 1)).filter (fun m => decide (mirDef a m = zero))).length * S.length
        ≤ (2 * S.length ^ w + S.length * ((tuples S w).filter bad).length) * S.length :=
          Nat.mul_le_mul_right _ hcount
      _ = 2 * S.length ^ (w + 1) + S.length * (((tuples S w).filter bad).length * S.length) := by
          rw [Nat.add_mul, Nat.pow_succ]; ac_rfl
      _ ≤ 2 * S.length ^ (w + 1) + S.length * (2 * w * S.length ^ w) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hbad) _
      _ = 2 * (w + 1) * S.length ^ (w + 1) := by
          rw [Nat.pow_succ]
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          ac_rfl

end Mirror

/-! ## 5. The reduction's weights -/

section Weights

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-- The reduction's batching combination as a polynomial in its weights
`ws = [h5, link, inc, overflow] ++ μ ++ λ`: `A + h5 B0 + inc B2 + overflow B3 + Σ_p μ_p M_p +
link Σ_q λ_q L_q`. -/
def wpoly (A B0 B2 B3 : R) (M L : List R) (ws : List R) : R :=
  add (add (add (add (add A (mul (ws.getD 0 zero) B0)) (mul (ws.getD 2 zero) B2)) (mul (ws.getD 3 zero) B3))
    (sumTo (fun p => mul (ws.getD (4 + p) zero) (M.getD p zero)) M.length))
    (mul (ws.getD 1 zero) (sumTo (fun q => mul (ws.getD (4 + M.length + q) zero) (L.getD q zero)) L.length))

theorem getD_lt {α : Type} (L : List α) (q : Nat) (d : α) (hq : q < L.length) : L.getD q d = L[q] := by
  simp [List.getD_eq_getElem?_getD, hq]

theorem getD_append_left' {α : Type} (p s : List α) (d : α) (i : Nat) (h : i < p.length) :
    (p ++ s).getD i d = p.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {α : Type} (p s : List α) (d : α) (q : Nat) :
    (p ++ s).getD (p.length + q) d = s.getD q d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- `linComb a₀` over a list of coefficients given by a function. -/
theorem linComb_fun (a₀ : R) (f : Nat → R) (n : Nat) (gs : List R) :
    linComb a₀ ((List.range n).map f) gs = add a₀ (sumTo (fun i => mul (gs.getD i zero) (f i)) n) := by
  rw [Wide.linComb_add, Wide.linComb_range]

theorem sumTo_four (f : Nat → R) : sumTo f 4 = add (add (add (f 0) (f 1)) (f 2)) (f 3) := by
  show add (add (add (add zero (f 0)) (f 1)) (f 2)) (f 3) = _
  rw [zero_add]

/-- **The weights catch a nonzero combination.** If any coefficient of `wpoly` is nonzero, it
vanishes on at most `2 |S|^(N-1)` of the weight tuples. -/
theorem weights_zero_count (S : List R) (hS : S.Nodup) (A B0 B2 B3 : R) (M L : List R)
    (hne : ¬ (A = zero ∧ B0 = zero ∧ B2 = zero ∧ B3 = zero ∧ (∀ x, x ∈ M → x = zero) ∧ (∀ x, x ∈ L → x = zero))) :
    ((tuples S (4 + M.length + L.length)).filter (fun ws => decide (wpoly A B0 B2 B3 M L ws = zero))).length
        * S.length ≤ 2 * S.length ^ (4 + M.length + L.length) := by
  -- `K p`: the part without the link.
  let coef : Nat → R := fun i => if i = 0 then B0 else if i = 1 then zero else if i = 2 then B2
    else if i = 3 then B3 else M.getD (i - 4) zero
  let K : List R → R := fun p => linComb A ((List.range (4 + M.length)).map coef) p
  let Lin : List R → R := fun s => sumTo (fun q => mul (s.getD q zero) (L.getD q zero)) L.length
  have hsplit : ∀ p, p ∈ tuples S (4 + M.length) → ∀ s, s ∈ tuples S L.length →
      wpoly A B0 B2 B3 M L (p ++ s) = add (K p) (mul (p.getD 1 zero) (Lin s)) := by
    intro p hp s hs
    have hpl : p.length = 4 + M.length := tuples_length S _ p hp
    have g : ∀ i, i < 4 + M.length → (p ++ s).getD i zero = p.getD i zero :=
      fun i hi => getD_append_left' p s zero i (by omega)
    unfold wpoly
    simp only [K, Lin]
    rw [linComb_fun, sumTo_split _ 4, g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega)]
    have hM : sumTo (fun i => mul (p.getD (4 + i) zero) (coef (4 + i))) M.length
        = sumTo (fun i => mul ((p ++ s).getD (4 + i) zero) (M.getD i zero)) M.length :=
      sumTo_congr _ (fun i hi => by
        rw [g (4 + i) (by omega)]
        simp only [coef, show ¬ (4 + i = 0) by omega, show ¬ (4 + i = 1) by omega,
          show ¬ (4 + i = 2) by omega, show ¬ (4 + i = 3) by omega, ↓reduceIte, Nat.add_sub_cancel_left])
    have hL : sumTo (fun q => mul ((p ++ s).getD (4 + M.length + q) zero) (L.getD q zero)) L.length
        = sumTo (fun q => mul (s.getD q zero) (L.getD q zero)) L.length :=
      sumTo_congr _ (fun q _ => by rw [← hpl, getD_append_right'])
    rw [hM, hL]
    rw [sumTo_four]
    simp only [coef, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 2 by decide, LawfulCommRing.mul_zero, add_zero, zero_add]
    ac_rfl
  by_cases hLz : ∀ x, x ∈ L → x = zero
  · -- No link: `K` alone, on the first `4 + |M|` weights.
    have hLin : ∀ s, Lin s = zero := fun s => sumTo_eq_zero _ (fun q hq => by
      rw [hLz (L.getD q zero) (by rw [getD_lt L q zero hq]; exact List.getElem_mem hq), LawfulCommRing.mul_zero])
    have hK : ((tuples S (4 + M.length)).filter (fun p => decide (K p = zero))).length * S.length
        ≤ 1 * S.length ^ (4 + M.length) := by
      by_cases hc : ∃ x, x ∈ (List.range (4 + M.length)).map coef ∧ x ≠ zero
      · have h := affine_zero_count S hS _ A hc
        rw [List.length_map, List.length_range] at h
        rw [Nat.one_mul]; exact h
      · have hA : A ≠ zero := by
          intro hA
          apply hne
          have hz : ∀ i, i < 4 + M.length → coef i = zero := fun i hi =>
            Classical.byContradiction (fun h => hc ⟨coef i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, h⟩)
          refine ⟨hA, by simpa [coef] using hz 0 (by omega), by simpa [coef] using hz 2 (by omega),
            by simpa [coef] using hz 3 (by omega), fun x hx => ?_, hLz⟩
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
          have := hz (4 + i) (by omega)
          simp only [coef, show ¬ (4 + i = 0) by omega, show ¬ (4 + i = 1) by omega,
            show ¬ (4 + i = 2) by omega, show ¬ (4 + i = 3) by omega, ↓reduceIte,
            Nat.add_sub_cancel_left, getD_lt M i zero hi] at this
          exact this
        have hz : ∀ p, K p = A := fun p => linComb_allZero A _ p (fun x hx =>
          Classical.byContradiction (fun h => hc ⟨x, hx, h⟩))
        have : (tuples S (4 + M.length)).filter (fun p => decide (K p = zero)) = [] :=
          List.filter_eq_nil_iff.mpr (fun p _ h => hA (by rw [← hz p]; exact of_decide_eq_true h))
        rw [this]; simp
    have h := count_pad_right S (4 + M.length) L.length 1 (fun p => decide (K p = zero))
      (fun ws => decide (wpoly A B0 B2 B3 M L ws = zero))
      (fun p hp s hs => by rw [hsplit p hp s hs, hLin, LawfulCommRing.mul_zero, add_zero]) hK
    exact count_weaken S _ 1 2 _ (by decide) h
  · -- A link coefficient: first the link weight is nonzero, then the `λ`s.
    obtain ⟨x, hx, hx0⟩ : ∃ x, x ∈ L ∧ x ≠ zero :=
      Classical.byContradiction (fun hno => hLz (fun x hx => Classical.byContradiction (fun h => hno ⟨x, hx, h⟩)))
    have hA : ((tuples S (4 + M.length)).filter (fun p => decide (p.getD 1 zero = zero))).length * S.length
        ≤ 1 * S.length ^ (4 + M.length) := by
      have h := affine_zero_count S hS ((List.range (4 + M.length)).map (fun i => if i = 1 then one else zero)) zero
        ⟨one, List.mem_map.mpr ⟨1, List.mem_range.mpr (by omega), rfl⟩, Ne.symm LawfulIntegralDomain.zero_ne_one⟩
      rw [List.length_map, List.length_range] at h
      rw [Nat.one_mul]
      refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun p hp h1 => ?_))) h
      apply decide_eq_true
      rw [linComb_fun, zero_add, sumTo_single _ 1 (fun v hv => by simp [hv, LawfulCommRing.mul_zero]) _ (by omega)]
      simp only [↓reduceIte, mul_one]
      exact of_decide_eq_true h1
    have hB : ∀ p, p ∈ tuples S (4 + M.length) → decide (p.getD 1 zero = zero) = false →
        ((tuples S L.length).filter (fun s => decide (wpoly A B0 B2 B3 M L (p ++ s) = zero))).length * S.length
          ≤ 1 * S.length ^ L.length := by
      intro p hp hp1
      have hp1' : p.getD 1 zero ≠ zero := of_decide_eq_false hp1
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
      have h := affine_zero_count S hS ((List.range L.length).map (fun q => mul (p.getD 1 zero) (L.getD q zero)))
        (K p) ⟨mul (p.getD 1 zero) (L.getD q zero), List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩,
          LawfulIntegralDomain.mul_ne_zero hp1' (by rw [getD_lt L q zero hq]; exact hx0)⟩
      rw [List.length_map, List.length_range] at h
      rw [Nat.one_mul]
      refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun s hs h1 => ?_))) h
      apply decide_eq_true
      have hw := of_decide_eq_true h1
      rw [hsplit p hp s hs] at hw
      refine Eq.trans ?_ hw
      rw [linComb_fun]
      congr 1
      simp only [Lin]
      rw [← sumTo_scale]
      exact sumTo_congr _ (fun q _ => by (try dsimp only); ac_rfl)
    have h := count_compose S (4 + M.length) L.length 1 1 (fun p => decide (p.getD 1 zero = zero))
      (fun ws => decide (wpoly A B0 B2 B3 M L ws = zero)) hA hB
    exact h

end Weights

end Shared

end Dsig.Piop.Twist
