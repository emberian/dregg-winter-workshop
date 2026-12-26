-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.HotwireLink
import Dsig.Piop.MirrorOneHot
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# The public row weights of Hotwire's row sum-check

`Rows` in `dsig-slab/src/hotwire_link.rs` multiplies each body by a public weight over the rows.
A `Weight` with a point is `scale · [start ≤ g < start + count] · eq(point, g - start)`, and the
verifier needs its multilinear extension at the sum-check point `z`. The Rust computes it with
`window(local, global, start, n)`: one pass over the bits of `global`, with a state per carry of
`start + i` and per borrow of `(n - 1) - i`.

* `windowRs` is that loop, statement for statement. `window_eq`: in characteristic 2 it is the
  extension at `global` of `winW start n (eq(local, ·))`, the weight it stands for.
* `maskedW` is the sum of prefix windows that `Term::masked` pushes for a public mask, and
  `maskedW_eq`: in characteristic 2 that sum is the mask times `eq(point, ·)`.
* `sumTo_window`, `mle_winW`: a sum against a window weight is the sum over the window's rows.

A weight without a point is the indicator of an interval. The Rust evaluates its extension with
`PrefixRobpW2` / `IntervalRobpW2` of `dsig-binfield`; here it is `mle (prefixTable T)` and
`mle (interval bounds k)` of `Dsig.Piop.HotwireLink`.
-/

namespace Dsig.Piop.HotwireRows

set_option autoImplicit false

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

/-! ## Sums against a window -/

section Sums

variable {R : Type} [LawfulCommRing R]

/-- `[s ≤ g < s + c] · h (g - s)`: a weight on the rows of one window. -/
def winW (s c : Nat) (h : Nat → R) : Nat → R :=
  fun g => if s ≤ g ∧ g < s + c then h (g - s) else zero

theorem sumTo_two (f : Nat → R) : sumTo f 2 = add (f 0) (f 1) := by
  show add (add zero (f 0)) (f 1) = _
  rw [zero_add]

/-- A sum whose terms vanish from `n` on, read on its first `n` terms. -/
theorem sumTo_prefix_of {f g : Nat → R} (n N : Nat) (hn : n ≤ N) (h1 : ∀ i, i < n → f i = g i)
    (h2 : ∀ i, n ≤ i → i < N → f i = zero) : sumTo f N = sumTo g n := by
  obtain ⟨e, rfl⟩ : ∃ e, N = n + e := ⟨N - n, by omega⟩
  have hz : sumTo (fun i => f (n + i)) e = zero :=
    sumTo_eq_zero e (fun i hi => h2 (n + i) (by omega) (by omega))
  rw [Shared.sumTo_split, sumTo_congr n h1, hz, add_zero]

/-- A sum against a window weight is the sum over the window. -/
theorem sumTo_window (s c N : Nat) (hN : s + c ≤ N) (h f : Nat → R) :
    sumTo (fun g => mul (winW s c h g) (f g)) N = sumTo (fun k => mul (h k) (f (s + k))) c := by
  obtain ⟨e, rfl⟩ : ∃ e, N = s + (c + e) := ⟨N - s - c, by omega⟩
  have h1 : sumTo (fun g => mul (winW s c h g) (f g)) s = zero :=
    sumTo_eq_zero s (fun g hg => by
      show mul (if s ≤ g ∧ g < s + c then h (g - s) else zero) (f g) = zero
      rw [ite_eq_right (by omega), LawfulCommRing.zero_mul])
  have h3 : sumTo (fun i => mul (winW s c h (s + (c + i))) (f (s + (c + i)))) e = zero :=
    sumTo_eq_zero e (fun g _ => by
      show mul (if s ≤ s + (c + g) ∧ s + (c + g) < s + c then h (s + (c + g) - s) else zero)
        (f (s + (c + g))) = zero
      rw [ite_eq_right (by omega), LawfulCommRing.zero_mul])
  have h2 : sumTo (fun i => mul (winW s c h (s + i)) (f (s + i))) c
      = sumTo (fun k => mul (h k) (f (s + k))) c :=
    sumTo_congr c (fun k hk => by
      show mul (if s ≤ s + k ∧ s + k < s + c then h (s + k - s) else zero) (f (s + k))
        = mul (h k) (f (s + k))
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left])
  rw [Shared.sumTo_split _ s (c + e), Shared.sumTo_split _ c e, h1, h2, h3, zero_add, add_zero]

/-- The extension of a window weight at `z`. -/
theorem mle_winW (s c : Nat) (h : Nat → R) (z : List R) (hN : s + c ≤ 2 ^ z.length) :
    mle (winW s c h) z = sumTo (fun k => mul (h k) (eqTab z (s + k))) c := by
  rw [← sum_eq_mul_eq_mle]
  exact (sumTo_congr _ (fun g _ => mul_comm _ _)).trans (sumTo_window s c _ hN h (eqTab z))

theorem winW_zero (c : Nat) (h : Nat → R) (g : Nat) :
    winW 0 c h g = if g < c then h g else zero := by
  show (if 0 ≤ g ∧ g < 0 + c then h (g - 0) else zero) = _
  by_cases hg : g < c
  · rw [ite_eq_left ⟨Nat.zero_le g, by omega⟩, ite_eq_left hg, Nat.sub_zero]
  · rw [ite_eq_right (fun h' => hg (by omega)), ite_eq_right hg]

theorem prefixTable_lt {T g : Nat} (h : g < T) : HotwireLink.prefixTable T g = (one : R) := by
  show (if decide (g < T) = true then one else zero) = (one : R)
  rw [ite_eq_left (decide_eq_true h)]

theorem prefixTable_ge {T g : Nat} (h : T ≤ g) : HotwireLink.prefixTable T g = (zero : R) := by
  show (if decide (g < T) = true then one else zero) = (zero : R)
  rw [ite_eq_right (fun h' => absurd (of_decide_eq_true h') (by omega))]

/-- A sum against the prefix indicator is the sum over the prefix. -/
theorem sumTo_prefix (T N : Nat) (hT : T ≤ N) (f : Nat → R) :
    sumTo (fun g => mul (f g) (HotwireLink.prefixTable T g)) N = sumTo f T :=
  sumTo_prefix_of T N hT
    (fun g hg => by
      show mul (f g) (HotwireLink.prefixTable T g) = f g
      rw [prefixTable_lt hg, mul_one])
    (fun g hg _ => by
      show mul (f g) (HotwireLink.prefixTable T g) = zero
      rw [prefixTable_ge hg, LawfulCommRing.mul_zero])

/-- The interval `[bounds k, bounds (k + 1))` as a difference of two prefixes. -/
theorem interval_val (bounds : Nat → Nat) (mono : ∀ i j, i ≤ j → bounds i ≤ bounds j) (k g : Nat) :
    (HotwireLink.interval bounds k g : R)
      = if bounds k ≤ g ∧ g < bounds (k + 1) then one else zero := by
  have hm := mono k (k + 1) (Nat.le_succ k)
  show sub (HotwireLink.prefixTable (bounds (k + 1)) g) (HotwireLink.prefixTable (bounds k) g) = _
  by_cases h1 : g < bounds k
  · have h1' : g < bounds (k + 1) := by omega
    rw [prefixTable_lt h1, prefixTable_lt h1', LawfulCommRing.sub_self,
      ite_eq_right (fun h' => absurd h'.1 (by omega))]
  · by_cases h2 : g < bounds (k + 1)
    · have h1' : bounds k ≤ g := by omega
      rw [prefixTable_lt h2, prefixTable_ge h1', LawfulCommRing.sub_zero, ite_eq_left ⟨h1', h2⟩]
    · have h1' : bounds k ≤ g := by omega
      have h2' : bounds (k + 1) ≤ g := by omega
      rw [prefixTable_ge h2', prefixTable_ge h1', LawfulCommRing.sub_self,
        ite_eq_right (fun h' => h2 h'.2)]

/-- `bitVal (decide p) · x`. -/
theorem bitVal_mul_ite (p : Prop) [Decidable p] (x : R) :
    mul (bitVal (decide p)) x = if p then x else zero := by
  by_cases h : p
  · rw [ite_eq_left h]
    show mul (if decide p = true then one else zero) x = x
    rw [ite_eq_left (decide_eq_true h), one_mul]
  · rw [ite_eq_right h]
    show mul (if decide p = true then one else zero) x = zero
    rw [ite_eq_right (fun h' => h (of_decide_eq_true h')), LawfulCommRing.zero_mul]

end Sums

#assert_std_axioms sumTo_two sumTo_prefix_of sumTo_window mle_winW winW_zero prefixTable_lt
  prefixTable_ge sumTo_prefix interval_val bitVal_mul_ite

/-! ## `window`, as the Rust runs it -/

section Window

variable {R : Type} [LawfulCommRing R]

/-- `[ONE + x, x][bit]`: the local coordinate's weight of a bit of the offset. -/
def bitW (x : R) (bit : Nat) : R := if bit = 0 then add one x else x

/-- `if sum % 2 == 0 { ONE + y } else { y }`: the global coordinate's weight of the sum's bit. -/
def outW (y : R) (sum : Nat) : R := if sum % 2 = 0 then add one y else y

/-- `usize::from(m < bit + borrow)`: the borrow out of one bit of `(n - 1) - i`. -/
def debt (mb bit borrow : Nat) : Nat := if mb < bit + borrow then 1 else 0

/-- One pass of the loop body: `next[sum / 2][debt] += weight * p * (..)` over
`states[carry][borrow]` and the two values of the offset's bit. `sb` and `mb` are the bits of
`start` and of `n - 1` at this position. -/
def winStep (sb mb : Nat) (x y : R) (st : Nat → Nat → R) : Nat → Nat → R :=
  fun c' d' => sumTo (fun c => sumTo (fun d => sumTo (fun bit =>
    if (sb + bit + c) / 2 = c' ∧ debt mb bit d = d' then
      mul (mul (st c d) (bitW x bit)) (outW y (sb + bit + c))
    else zero) 2) 2) 2

/-- The loop over the coordinates of `global`, low bit first. A missing coordinate of `local`
is zero. -/
def winLoop : List R → List R → Nat → Nat → (Nat → Nat → R) → (Nat → Nat → R)
  | _, [], _, _, st => st
  | xs, y :: ys, s, m, st =>
    winLoop xs.tail ys (s / 2) (m / 2) (winStep (s % 2) (m % 2) (xs.headD zero) y st)

/-- `[[ONE, ZERO], [ZERO, ZERO]]`. -/
def st0 : Nat → Nat → R := fun c d => if c = 0 ∧ d = 0 then one else zero

/-- `window(local, global, start, n)` of `hotwire_link.rs`: `states[0][0]` after the loop. -/
def windowRs (loc glob : List R) (start n : Nat) : R :=
  if n = 0 then zero else winLoop loc glob start (n - 1) st0 0 0

/-- The value of the remaining passes from the state `[c][d]`. -/
def winF : List R → List R → Nat → Nat → Nat → Nat → R
  | _, [], _, _, c, d => if c = 0 ∧ d = 0 then one else zero
  | xs, y :: ys, s, m, c, d =>
    add (mul (mul (bitW (xs.headD zero) 0) (outW y (s % 2 + 0 + c)))
          (winF xs.tail ys (s / 2) (m / 2) ((s % 2 + 0 + c) / 2) (debt (m % 2) 0 d)))
        (mul (mul (bitW (xs.headD zero) 1) (outW y (s % 2 + 1 + c)))
          (winF xs.tail ys (s / 2) (m / 2) ((s % 2 + 1 + c) / 2) (debt (m % 2) 1 d)))

/-- The loop is linear in its state. -/
theorem winLoop_eq : ∀ (ys xs : List R) (s m : Nat) (st : Nat → Nat → R),
    winLoop xs ys s m st 0 0 =
      add (add (mul (st 0 0) (winF xs ys s m 0 0)) (mul (st 0 1) (winF xs ys s m 0 1)))
        (add (mul (st 1 0) (winF xs ys s m 1 0)) (mul (st 1 1) (winF xs ys s m 1 1)))
  | [], xs, s, m, st => by
    simp only [winLoop, winF]
    simp
    field_alg
  | y :: ys, xs, s, m, st => by
    have ih := winLoop_eq ys xs.tail (s / 2) (m / 2) (winStep (s % 2) (m % 2) (xs.headD zero) y st)
    show winLoop xs.tail ys (s / 2) (m / 2) (winStep (s % 2) (m % 2) (xs.headD zero) y st) 0 0 = _
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;>
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      (simp only [winF, hs, hm, winStep, sumTo_two, debt, bitW, outW]
       simp
       field_alg)

/-- The local point's weight of the offset `i` on `L` bits. -/
def padEq : List R → Nat → Nat → R
  | _, 0, _ => one
  | xs, L + 1, i => mul (bitW (xs.headD zero) (i % 2)) (padEq xs.tail L (i / 2))

/-- With every coordinate present, that is `eq(local, i)`. -/
theorem padEq_eq (h2 : Char2 R) : ∀ (L : Nat) (xs : List R) (i : Nat), xs.length ≤ L →
    i < 2 ^ xs.length → padEq xs L i = eqTab xs i
  | 0, xs, i, hL, _ => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx
    rfl
  | L + 1, [], i, _, hi => by
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    have hb : bitW (zero : R) (0 % 2) = one := by
      show (if 0 % 2 = 0 then add one zero else zero) = (one : R)
      rw [ite_eq_left (by decide), add_zero]
    have ih := padEq_eq h2 L ([] : List R) 0 (Nat.zero_le _) (Nat.two_pow_pos _)
    show mul (bitW zero (0 % 2)) (padEq ([] : List R) L (0 / 2)) = one
    rw [hb, one_mul]
    exact ih
  | L + 1, x :: xs, i, hL, hi => by
    have hp : 2 ^ (x :: xs).length = 2 * 2 ^ xs.length := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    rw [hp] at hi
    have ih := padEq_eq h2 L xs (i / 2) (Nat.le_of_succ_le_succ hL) (by omega)
    show mul (bitW x (i % 2)) (padEq xs L (i / 2))
      = mul (if i % 2 = 1 then x else sub one x) (eqTab xs (i / 2))
    rw [ih, sub_char2 h2]
    congr 1
    show (if i % 2 = 0 then add one x else x) = if i % 2 = 1 then x else add one x
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left h]

/-- One offset's term of one pass, for the bit `b` of the offset. -/
theorem win_term (h2 : Char2 R) (xs : List R) (y : R) (ys : List R) (N s m c d i b : Nat)
    (hb : b ≤ 1) (hd : d ≤ 1) :
    mul (mul (bitW (xs.headD zero) b) (outW y (s % 2 + b + c)))
        (if i + debt (m % 2) b d ≤ m / 2 ∧ s / 2 + i + (s % 2 + b + c) / 2 < N then
          mul (padEq xs.tail ys.length i) (eqTab ys (s / 2 + i + (s % 2 + b + c) / 2)) else zero)
      = if 2 * i + b + d ≤ m ∧ s + (2 * i + b) + c < 2 * N then
          mul (padEq xs (ys.length + 1) (2 * i + b)) (eqTab (y :: ys) (s + (2 * i + b) + c))
        else zero := by
  have e1 : (2 * i + b) % 2 = b := by omega
  have e2 : (2 * i + b) / 2 = i := by omega
  have e3 : (s + (2 * i + b) + c) / 2 = s / 2 + i + (s % 2 + b + c) / 2 := by omega
  have e4 : (s + (2 * i + b) + c) % 2 = (s % 2 + b + c) % 2 := by omega
  have hcond : (2 * i + b + d ≤ m ∧ s + (2 * i + b) + c < 2 * N) ↔
      (i + debt (m % 2) b d ≤ m / 2 ∧ s / 2 + i + (s % 2 + b + c) / 2 < N) := by
    unfold debt
    split <;> omega
  have ho : outW y (s % 2 + b + c) = if (s % 2 + b + c) % 2 = 1 then y else add one y := by
    show (if (s % 2 + b + c) % 2 = 0 then add one y else y) = _
    rcases Nat.mod_two_eq_zero_or_one (s % 2 + b + c) with h0 | h0
    · rw [ite_eq_left h0, ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_left h0]
  by_cases h : i + debt (m % 2) b d ≤ m / 2 ∧ s / 2 + i + (s % 2 + b + c) / 2 < N
  · rw [ite_eq_left h, ite_eq_left (hcond.mpr h)]
    show _ = mul (mul (bitW (xs.headD zero) ((2 * i + b) % 2)) (padEq xs.tail ys.length ((2 * i + b) / 2)))
      (mul (if (s + (2 * i + b) + c) % 2 = 1 then y else sub one y)
        (eqTab ys ((s + (2 * i + b) + c) / 2)))
    rw [e1, e2, e3, e4, sub_char2 h2, ho]
    field_alg
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hcond.mp h')), LawfulCommRing.mul_zero]

/-- The remaining passes from `[c][d]`, as a sum over the offsets: the offset `i` counts when
the borrow dies (`i + d ≤ m`) and no carry leaves the top (`s + i + c < 2^L`). -/
theorem winF_eq (h2 : Char2 R) : ∀ (ys xs : List R) (s m c d : Nat),
    s < 2 ^ ys.length → m < 2 ^ ys.length → c ≤ 1 → d ≤ 1 →
    winF xs ys s m c d = sumTo (fun i =>
      if i + d ≤ m ∧ s + i + c < 2 ^ ys.length then
        mul (padEq xs ys.length i) (eqTab ys (s + i + c)) else zero) (2 ^ ys.length)
  | [], xs, s, m, c, d, hs, hm, _, _ => by
    have hs0 : s = 0 := by simpa using hs
    have hm0 : m = 0 := by simpa using hm
    subst hs0
    subst hm0
    show (if c = 0 ∧ d = 0 then one else zero)
      = add zero (if 0 + d ≤ 0 ∧ 0 + 0 + c < 1 then mul one one else zero)
    by_cases h : c = 0 ∧ d = 0
    · rw [ite_eq_left h, ite_eq_left (by omega), mul_one, zero_add]
    · rw [ite_eq_right h, ite_eq_right (by omega), zero_add]
  | y :: ys, xs, s, m, c, d, hs, hm, hc, hd => by
    have hp : 2 ^ (y :: ys).length = 2 * 2 ^ ys.length := by
      rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    rw [hp] at hs hm
    have hd0 : debt (m % 2) 0 d ≤ 1 := by unfold debt; split <;> omega
    have hd1 : debt (m % 2) 1 d ≤ 1 := by unfold debt; split <;> omega
    have ih0 := winF_eq h2 ys xs.tail (s / 2) (m / 2) ((s % 2 + 0 + c) / 2) (debt (m % 2) 0 d)
      (by omega) (by omega) (by omega) hd0
    have ih1 := winF_eq h2 ys xs.tail (s / 2) (m / 2) ((s % 2 + 1 + c) / 2) (debt (m % 2) 1 d)
      (by omega) (by omega) (by omega) hd1
    show add (mul (mul (bitW (xs.headD zero) 0) (outW y (s % 2 + 0 + c)))
          (winF xs.tail ys (s / 2) (m / 2) ((s % 2 + 0 + c) / 2) (debt (m % 2) 0 d)))
        (mul (mul (bitW (xs.headD zero) 1) (outW y (s % 2 + 1 + c)))
          (winF xs.tail ys (s / 2) (m / 2) ((s % 2 + 1 + c) / 2) (debt (m % 2) 1 d))) = _
    rw [ih0, ih1, hp, sumTo_double, ← Shared.sumTo_scale, ← Shared.sumTo_scale]
    congr 1
    · exact sumTo_congr _ (fun i _ =>
        win_term h2 xs y ys (2 ^ ys.length) s m c d i 0 (Nat.zero_le 1) hd)
    · exact sumTo_congr _ (fun i _ =>
        win_term h2 xs y ys (2 ^ ys.length) s m c d i 1 (Nat.le_refl 1) hd)

/-- **`window` is the extension of the weight it stands for.** For a window of `n` rows from
`start` inside the cube of `global`, with `n` offsets inside the cube of `local`,
`window(local, global, start, n) = Σ_{i<n} eq(local, i) eq(global, start + i)`, the extension at
`global` of `[start ≤ g < start + n] · eq(local, g - start)`. -/
theorem window_eq (h2 : Char2 R) (loc glob : List R) (start n : Nat)
    (hloc : loc.length ≤ glob.length) (hn : n ≤ 2 ^ loc.length)
    (hfit : start + n ≤ 2 ^ glob.length) :
    windowRs loc glob start n = mle (winW start n (eqTab loc)) glob := by
  rw [mle_winW _ _ _ _ hfit]
  unfold windowRs
  by_cases h0 : n = 0
  · subst h0
    rw [ite_eq_left rfl]
    rfl
  · have e00 : (st0 : Nat → Nat → R) 0 0 = one := by simp [st0]
    have e01 : (st0 : Nat → Nat → R) 0 1 = zero := by simp [st0]
    have e10 : (st0 : Nat → Nat → R) 1 0 = zero := by simp [st0]
    have e11 : (st0 : Nat → Nat → R) 1 1 = zero := by simp [st0]
    have hz : ∀ a b c v : R,
        add (add (mul one v) (mul zero a)) (add (mul zero b) (mul zero c)) = v := by
      intro a b c v
      field_alg
    rw [ite_eq_right h0, winLoop_eq, e00, e01, e10, e11, hz,
      winF_eq h2 glob loc start (n - 1) 0 0 (by omega) (by omega) (Nat.zero_le _) (Nat.zero_le _)]
    refine sumTo_prefix_of n (2 ^ glob.length) (by omega) (fun i hi => ?_) (fun i hi _ => ?_)
    · show (if i + 0 ≤ n - 1 ∧ start + i + 0 < 2 ^ glob.length then
          mul (padEq loc glob.length i) (eqTab glob (start + i + 0)) else zero)
        = mul (eqTab loc i) (eqTab glob (start + i))
      have hi' : i < 2 ^ loc.length := by omega
      rw [ite_eq_left (by omega), padEq_eq h2 _ loc i hloc hi', Nat.add_zero]
    · show (if i + 0 ≤ n - 1 ∧ start + i + 0 < 2 ^ glob.length then
          mul (padEq loc glob.length i) (eqTab glob (start + i + 0)) else zero) = zero
      rw [ite_eq_right (by omega)]

end Window

#assert_std_axioms winLoop_eq padEq_eq win_term winF_eq window_eq

/-! ## `Term::masked`: a public mask as a sum of prefixes -/

section Masked

variable {R : Type} [LawfulCommRing R]

/-- The mask followed by `false`, as `mask.chain([false])` reads it. -/
def maskB (mask : Nat → Bool) (M i : Nat) : Bool := decide (i < M) && mask i

/-- `live != used && i > 0`: the mask changes between `i - 1` and `i`. -/
def cutAt (mask : Nat → Bool) (M i : Nat) : Bool :=
  decide (0 < i) && (maskB mask M (i - 1) != maskB mask M i)

/-- The weights `masked` pushes: a prefix `[0, i)` for each change `i` of the mask. -/
def maskedW (mask : Nat → Bool) (M : Nat) (h : Nat → R) : Nat → R :=
  fun g => sumTo (fun i => if cutAt mask M i = true then winW 0 i h g else zero) (M + 1)

/-- Their extensions at `z`, as `Weight::at` computes them. -/
def maskedRs (mask : Nat → Bool) (M : Nat) (point z : List R) : R :=
  sumTo (fun i => if cutAt mask M i = true then windowRs point z 0 i else zero) (M + 1)

def maskR (mask : Nat → Bool) (M : Nat) : Nat → R := fun i => bitVal (maskB mask M i)

theorem cut_term (h2 : Char2 R) (a b : Bool) (pos lt : Prop) [Decidable pos] [Decidable lt] (x : R) :
    (if (decide pos && (a != b)) = true then (if lt then x else zero) else zero)
      = mul (if pos ∧ lt then add (bitVal a) (bitVal b) else zero) x := by
  have h11 : add (one : R) one = zero := h2
  cases a <;> cases b <;> by_cases hp : pos <;> by_cases hl : lt <;>
    simp [hp, hl, bitVal, h11, zero_add, add_zero, LawfulCommRing.zero_mul, one_mul]

/-- In characteristic 2 the differences of consecutive values telescope. -/
theorem tele (h2 : Char2 R) (v : Nat → R) (g : Nat) : ∀ K,
    sumTo (fun i => if 0 < i ∧ g < i then add (v (i - 1)) (v i) else zero) (K + 1)
      = if g ≤ K then add (v g) (v K) else zero
  | 0 => by
    show add zero (if 0 < 0 ∧ g < 0 then add (v (0 - 1)) (v 0) else zero) = _
    rw [ite_eq_right (by omega), zero_add]
    by_cases hg : g ≤ 0
    · have hg0 : g = 0 := by omega
      subst hg0
      rw [ite_eq_left (Nat.le_refl 0), add_self_char2 h2]
    · rw [ite_eq_right hg]
  | K + 1 => by
    have ih := tele h2 v g K
    show add (sumTo (fun i => if 0 < i ∧ g < i then add (v (i - 1)) (v i) else zero) (K + 1))
      (if 0 < K + 1 ∧ g < K + 1 then add (v (K + 1 - 1)) (v (K + 1)) else zero) = _
    rw [ih, Nat.add_sub_cancel]
    by_cases h1 : g ≤ K
    · have h1' : g ≤ K + 1 := by omega
      rw [ite_eq_left h1, ite_eq_left ⟨Nat.succ_pos K, by omega⟩, ite_eq_left h1', add_assoc,
        add_cancel_left_char2 h2 (v K) (v (K + 1))]
    · by_cases h3 : g = K + 1
      · subst h3
        rw [ite_eq_right h1, ite_eq_right (fun h' => absurd h'.2 (Nat.lt_irrefl _)),
          ite_eq_left (Nat.le_refl _), add_self_char2 h2 (v (K + 1)), add_zero]
      · have h1' : ¬ g ≤ K + 1 := by omega
        rw [ite_eq_right h1, ite_eq_right (fun h' => absurd h'.2 (by omega)), ite_eq_right h1',
          add_zero]

/-- **The prefixes of a mask sum to the mask.** In characteristic 2, the weights `masked`
pushes add up to `[g < M ∧ mask g] · h g`. -/
theorem maskedW_eq (h2 : Char2 R) (mask : Nat → Bool) (M : Nat) (h : Nat → R) (g : Nat) :
    maskedW mask M h g = if g < M ∧ mask g = true then h g else zero := by
  have hterm : ∀ i, (if cutAt mask M i = true then winW 0 i h g else zero)
      = mul (if 0 < i ∧ g < i then add (maskR mask M (i - 1)) (maskR mask M i) else zero) (h g) :=
    fun i => by
      rw [winW_zero]
      exact cut_term h2 (maskB mask M (i - 1)) (maskB mask M i) (0 < i) (g < i) (h g)
  show sumTo (fun i => if cutAt mask M i = true then winW 0 i h g else zero) (M + 1) = _
  rw [sumTo_congr _ (fun i _ => hterm i), Shared.sumTo_scale_right, tele h2 (maskR mask M) g M]
  have hM : maskR (R := R) mask M M = zero := by
    show (if (decide (M < M) && mask M) = true then one else zero) = (zero : R)
    rw [ite_eq_right (by simp)]
  by_cases hg : g < M
  · have hgv : maskR (R := R) mask M g = bitVal (mask g) := by
      show bitVal (decide (g < M) && mask g) = bitVal (mask g)
      rw [decide_eq_true hg, Bool.true_and]
    rw [ite_eq_left (Nat.le_of_lt hg), hM, hgv, add_zero]
    cases hm : mask g
    · rw [ite_eq_right (fun h' => absurd h'.2 (by simp))]
      show mul (if false = true then one else zero) (h g) = zero
      rw [ite_eq_right (by simp), LawfulCommRing.zero_mul]
    · rw [ite_eq_left ⟨hg, rfl⟩]
      show mul (if true = true then one else zero) (h g) = h g
      rw [ite_eq_left rfl, one_mul]
  · by_cases hgM : g = M
    · subst hgM
      rw [ite_eq_left (Nat.le_refl _), add_self_char2 h2, LawfulCommRing.zero_mul,
        ite_eq_right (fun h' => hg h'.1)]
    · rw [ite_eq_right (by omega), LawfulCommRing.zero_mul, ite_eq_right (fun h' => hg h'.1)]

/-- The Rust's value of a masked weight at `z` is the extension of the masked table. -/
theorem maskedRs_eq (h2 : Char2 R) (mask : Nat → Bool) (M : Nat) (point z : List R)
    (hpz : point.length ≤ z.length) (hM : M ≤ 2 ^ point.length) (hz : M ≤ 2 ^ z.length) :
    maskedRs mask M point z = mle (maskedW mask M (eqTab point)) z := by
  show _ = mle (fun g => sumTo (fun i =>
    if cutAt mask M i = true then winW 0 i (eqTab point) g else zero) (M + 1)) z
  rw [mle_sumTo (fun i g => if cutAt mask M i = true then winW 0 i (eqTab point) g else zero)]
  apply sumTo_congr
  intro i hi
  by_cases hc : cutAt mask M i = true
  · rw [ite_eq_left hc]
    show _ = mle (fun g => if cutAt mask M i = true then winW 0 i (eqTab point) g else zero) z
    rw [mle_congr (w := winW 0 i (eqTab point)) z (fun g _ => ite_eq_left hc)]
    exact window_eq h2 point z 0 i hpz (by omega) (by omega)
  · rw [ite_eq_right hc]
    show _ = mle (fun g => if cutAt mask M i = true then winW 0 i (eqTab point) g else zero) z
    rw [mle_congr (w := fun _ => zero) z (fun g _ => ite_eq_right hc), mle_const]

end Masked

#assert_std_axioms cut_term tele maskedW_eq maskedRs_eq

end Dsig.Piop.HotwireRows
