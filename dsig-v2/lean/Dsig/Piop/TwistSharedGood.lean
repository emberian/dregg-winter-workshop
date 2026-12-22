-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Piop.TwistSharedSound

/-!
# `Dsig.Piop.TwistSharedGood` — good tables are a consistent port trace

`SInst.Good` states what the one-address Twist proves, on the committed tables and the consumer's
columns: every digit's full vector is a unit vector (so cycle `j` has a base `A_j`, `base`), the
consumer's base bits are `A_j`'s, every port fits (`A_j + n - 1 < 2^κ`), and every word the
consumer reads is the memory before the cycle at `A_j + l`, the memory (`memS`) being the initial
words with each cycle's `n` words overwritten by the read plus the increment.

`good_of_tables`: the good tables of `Dsig.Piop.TwistSharedSound` (`TGood`) are `Good`, by the
carry chain of `Dsig.Piop.TwistPorts` on one-hot digits (`HB_eq`: the chain at a Boolean address
is the indicator of `A_j + l`; an overflow leaves a nonzero overflow entry). So
`twist_shared_sound`: if the tables are not `Good`, the accepting tuples with every claim true
are counted.
-/

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing
open Dsig.Piop.TwistPorts (Digit chainEntry OneHotAt digitProd)

namespace Shared

section Digits

variable {R : Type} [LawfulCommRing R]

/-- The number the digits `as` spell, low first. -/
def baseOf : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | w :: ws, as => as 0 + 2 ^ w * baseOf ws (fun i => as (i + 1))

theorem baseOf_lt : ∀ (ws : List Nat) (as : Nat → Nat), (∀ i, i < ws.length → as i < 2 ^ ws.getD i 0) →
    baseOf ws as < 2 ^ ws.sum
  | [], _, _ => by simp [baseOf]
  | w :: ws, as, h => by
    have h0 := h 0 (by simp)
    have ih := baseOf_lt ws (fun i => as (i + 1)) (fun i hi => h (i + 1) (by simp; omega))
    simp only [List.getD_cons_zero] at h0
    show as 0 + 2 ^ w * baseOf ws _ < 2 ^ (w + ws.sum)
    rw [Nat.pow_add]
    have := Nat.mul_le_mul_left (2 ^ w) (show baseOf ws (fun i => as (i + 1)) + 1 ≤ 2 ^ ws.sum by omega)
    rw [Nat.mul_succ] at this
    omega

theorem testBit_baseOf : ∀ (ws : List Nat) (as : Nat → Nat), (∀ i, i < ws.length → as i < 2 ^ ws.getD i 0) →
    ∀ c, c < ws.length → ∀ t, t < ws.getD c 0 → (baseOf ws as).testBit ((ws.take c).sum + t) = (as c).testBit t
  | [], _, _, c, hc, _, _ => absurd hc (by simp)
  | w :: ws, as, h, c, hc, t, ht => by
    have h0 := h 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    show (as 0 + 2 ^ w * baseOf ws _).testBit _ = _
    rw [Nat.add_comm (as 0), Nat.testBit_two_pow_mul_add _ h0]
    cases c with
    | zero =>
      have e : (List.take 0 (w :: ws)).sum + t = t := by simp
      simp only [List.getD_cons_zero] at ht
      rw [e, if_pos ht]
    | succ c =>
      have e : (List.take (c + 1) (w :: ws)).sum + t = w + ((ws.take c).sum + t) := by
        simp only [List.take_succ_cons, List.sum_cons]; omega
      simp only [List.getD_cons_succ] at ht
      rw [e, if_neg (by omega), Nat.add_sub_cancel_left]
      exact testBit_baseOf ws (fun i => as (i + 1)) (fun i hi => h (i + 1) (by simp; omega)) c
        (by simp at hc; omega) t ht

/-- The indicator of `a`. -/
def ind (a v : Nat) : R := if v = a then one else zero

/-- The port's digits paired with the base's digits: one-hot vectors at `as i`, offsets `ls i`, and
`f_i` the indicator of digit `i` of the address `k`. -/
def psOf : List Nat → (Nat → Nat) → (Nat → Nat) → Nat → List (Digit R × Nat)
  | [], _, _, _ => []
  | w :: ws, ls, as, k =>
    (⟨w, ls 0, ind (as 0), fun v => bitVal (decide (v = k % 2 ^ w))⟩, as 0)
      :: psOf ws (fun i => ls (i + 1)) (fun i => as (i + 1)) (k / 2 ^ w)

theorem entry_congr (w l : Nat) (e e' f : Nat → R) (h : ∀ v, v < 2 ^ w → e v = e' v) (a b : Nat) :
    Digit.entry (⟨w, l, e, f⟩ : Digit R) a b = Digit.entry (⟨w, l, e', f⟩ : Digit R) a b := by
  unfold Digit.entry
  simp only [vsum_eq_sumTo]
  apply sumTo_congr
  intro v hv
  simp only [h v hv]

/-- On digits whose vectors are one-hot at `as i` below their radix, the chain is the chain of
`psOf`. -/
theorem chain_psOf : ∀ (ws : List Nat) (ls : Nat → Nat) (es : Nat → Nat → R) (as : Nat → Nat) (k : Nat),
    (∀ i, i < ws.length → ∀ v, v < 2 ^ ws.getD i 0 → es i v = ind (as i) v) → ∀ c b,
    chainEntry (digsB ws ls es k) c b = chainEntry ((psOf ws ls as k).map Prod.fst) c b
  | [], _, _, _, _, _, _, _ => rfl
  | w :: ws, ls, es, as, k, h, c, b => by
    have h0 : ∀ v, v < 2 ^ w → es 0 v = ind (as 0) v := fun v hv => h 0 (by simp) v (by simpa using hv)
    have ih := fun c' => chain_psOf ws (fun i => ls (i + 1)) (fun i => es (i + 1)) (fun i => as (i + 1)) (k / 2 ^ w)
      (fun i hi v hv => h (i + 1) (by simp; omega) v (by simpa using hv)) c' b
    show add (mul (Digit.entry _ c 0) (chainEntry (digsB ws _ _ _) 0 b)) (mul (Digit.entry _ c 1) (chainEntry (digsB ws _ _ _) 1 b))
      = add (mul (Digit.entry _ c 0) (chainEntry ((psOf ws _ _ _).map Prod.fst) 0 b))
          (mul (Digit.entry _ c 1) (chainEntry ((psOf ws _ _ _).map Prod.fst) 1 b))
    rw [ih 0, ih 1, entry_congr w (ls 0) (es 0) (ind (as 0)) _ h0 c 0, entry_congr w (ls 0) (es 0) (ind (as 0)) _ h0 c 1]

theorem base_psOf : ∀ (ws : List Nat) (ls as : Nat → Nat) (k : Nat), TwistPorts.base (psOf (R := R) ws ls as k) = baseOf ws as
  | [], _, _, _ => rfl
  | w :: ws, ls, as, k => by
    show as 0 + 2 ^ w * TwistPorts.base (psOf ws _ _ _) = _
    rw [base_psOf ws]; rfl

theorem offset_psOf : ∀ (ws : List Nat) (ls as : Nat → Nat) (k : Nat), TwistPorts.offset (psOf (R := R) ws ls as k) = baseOf ws ls
  | [], _, _, _ => rfl
  | w :: ws, ls, as, k => by
    show ls 0 + 2 ^ w * TwistPorts.offset (psOf ws _ _ _) = _
    rw [offset_psOf ws]; rfl

theorem width_psOf : ∀ (ws : List Nat) (ls as : Nat → Nat) (k : Nat), TwistPorts.width (psOf (R := R) ws ls as k) = ws.sum
  | [], _, _, _ => rfl
  | w :: ws, ls, as, k => by
    show w + TwistPorts.width (psOf ws _ _ _) = _
    rw [width_psOf ws]; rfl

theorem oneHot_psOf : ∀ (ws : List Nat) (ls as : Nat → Nat) (k : Nat),
    (∀ i, i < ws.length → as i < 2 ^ ws.getD i 0 ∧ ls i < 2 ^ ws.getD i 0) →
    ∀ p, p ∈ psOf (R := R) ws ls as k → OneHotAt p.1 p.2
  | [], _, _, _, _, p, hp => absurd hp (by simp [psOf])
  | w :: ws, ls, as, k, h, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨ha, hl⟩ := h 0 (by simp)
      simp only [List.getD_cons_zero] at ha hl
      exact ⟨ha, hl, fun v => rfl⟩
    · exact oneHot_psOf ws _ _ _ (fun i hi => h (i + 1) (by simp; omega)) p hp

theorem bitVal_and (p q : Bool) : mul (bitVal p : R) (bitVal q) = bitVal (p && q) := by
  cases p <;> cases q <;> simp [bitVal, mul_one, LawfulCommRing.mul_zero, LawfulCommRing.zero_mul]

/-- With `f_i` the indicator of `k`'s digits, the product over the digits of `x` is `[x = k]`
below `2^W`. -/
theorem digitProd_psOf : ∀ (ws : List Nat) (ls as : Nat → Nat) (k x : Nat), k < 2 ^ ws.sum →
    digitProd (psOf (R := R) ws ls as k) x = bitVal (decide (x % 2 ^ ws.sum = k))
  | [], _, _, k, x, hk => by
    have : k = 0 := by simpa using hk
    subst this
    show digitProd [] x = _
    simp [digitProd, bitVal, Nat.mod_one]
  | w :: ws, ls, as, k, x, hk => by
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos _
    have hk' : k / 2 ^ w < 2 ^ ws.sum := by
      simp only [List.sum_cons, Nat.pow_add] at hk
      exact (Nat.div_lt_iff_lt_mul hpos).2 (by rw [Nat.mul_comm]; exact hk)
    show mul (bitVal (decide (x % 2 ^ w = k % 2 ^ w))) (digitProd (psOf ws _ _ (k / 2 ^ w)) (x / 2 ^ w)) = _
    rw [digitProd_psOf ws _ _ _ _ hk']
    have hiff : (x % 2 ^ w = k % 2 ^ w ∧ x / 2 ^ w % 2 ^ ws.sum = k / 2 ^ w) ↔ x % 2 ^ (w :: ws).sum = k := by
      simp only [List.sum_cons]
      rw [Nat.pow_add, Nat.mod_mul]
      constructor
      · rintro ⟨h1, h2⟩
        rw [h1, h2]
        have := Nat.mod_add_div k (2 ^ w)
        omega
      · intro h
        have hx1 : (x % 2 ^ w + 2 ^ w * (x / 2 ^ w % 2 ^ ws.sum)) % 2 ^ w = x % 2 ^ w := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
        have hx2 : (x % 2 ^ w + 2 ^ w * (x / 2 ^ w % 2 ^ ws.sum)) / 2 ^ w = x / 2 ^ w % 2 ^ ws.sum := by
          rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (Nat.mod_lt _ hpos), Nat.zero_add]
        rw [h] at hx1 hx2
        exact ⟨hx1.symm, hx2.symm⟩
    by_cases h1 : x % 2 ^ w = k % 2 ^ w <;> by_cases h2 : x / 2 ^ w % 2 ^ ws.sum = k / 2 ^ w
    · rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true (hiff.mp ⟨h1, h2⟩)]; simp [bitVal, mul_one]
    · rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false (fun h => h2 (hiff.mpr h).2)]
      simp [bitVal, LawfulCommRing.mul_zero]
    · rw [decide_eq_false h1, decide_eq_true h2, decide_eq_false (fun h => h1 (hiff.mpr h).1)]
      simp [bitVal, LawfulCommRing.zero_mul]
    · rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false (fun h => h1 (hiff.mpr h).1)]
      simp [bitVal, LawfulCommRing.zero_mul]

theorem baseOf_zero : ∀ ws : List Nat, baseOf ws (fun _ => 0) = 0
  | [] => rfl
  | w :: ws => by show 0 + 2 ^ w * baseOf ws (fun _ => 0) = 0; rw [baseOf_zero ws]; simp

theorem baseOf_offs (ws : List Nat) (l : Nat) : baseOf ws (SInst.offs l) = if ws = [] then 0 else l := by
  cases ws with
  | nil => rfl
  | cons w ws =>
    show SInst.offs l 0 + 2 ^ w * baseOf ws (fun i => SInst.offs l (i + 1)) = _
    have h' : (fun i => SInst.offs l (i + 1)) = fun _ => 0 := funext (fun i => by unfold SInst.offs; simp)
    rw [h', baseOf_zero]; unfold SInst.offs; simp

end Digits

namespace SInst

variable {R : Type} [LawfulCommRing R] [DecidableEq R] (I : SInst R)

/-- The position of a unit vector's one (the last below `N` that is one). -/
def oneAt (a : Nat → R) : Nat → Nat
  | 0 => 0
  | N + 1 => if a N = one then N else oneAt a N

theorem oneAt_unit (hne : (one : R) ≠ zero) (a : Nat → R) (k₀ : Nat) (hu : ∀ k, k < k₀ + 1 → a k = if k = k₀ then one else zero) :
    ∀ N, k₀ < N → (∀ k, k < N → a k = if k = k₀ then one else zero) → oneAt a N = k₀
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, h, hN => by
    unfold oneAt
    by_cases hk : N = k₀
    · subst hk; rw [if_pos (by rw [hN N (by omega), if_pos rfl])]
    · rw [if_neg (by rw [hN N (by omega), if_neg hk]; exact Ne.symm hne)]
      exact oneAt_unit hne a k₀ hu N (by omega) (fun k hk' => hN k (by omega))

/-- Digit `i` of cycle `j`'s base. -/
def dig (i j : Nat) : Nat := oneAt (fun v => I.fullV i v j) (2 ^ I.wd i)
/-- Cycle `j`'s base `A_j`. -/
def base (j : Nat) : Nat := baseOf I.cs (fun i => I.dig i j)

/-- **The memory before cycle `j`**: the initial words, each cycle's `n` words overwritten by the
word read plus its increment. -/
def memS : Nat → Nat → R
  | 0, k => I.init k
  | j + 1, k =>
    if I.base j ≤ k ∧ k < I.base j + I.n then add (I.rvW (k - I.base j + I.n * j)) (I.incW (k - I.base j) j)
    else memS j k

/-- **What the one-address Twist proves**, on the tables. -/
abbrev Good : Prop :=
  I.TU
    ∧ (∀ q, q < I.nb → ∀ j, j < 2 ^ I.τ → I.RaBit (I.bitOf q) j = bitVal ((I.base j).testBit (I.bitOf q)))
    ∧ (∀ j, j < 2 ^ I.τ → I.base j + I.n - 1 < 2 ^ I.κ)
    ∧ (∀ j, j < 2 ^ I.τ → ∀ l, l < I.n → I.rvW (l + I.n * j) = I.memS j (I.base j + l))

variable (hne : (one : R) ≠ zero)
include hne

theorem unit_at (hU : I.TU) (i : Nat) (hi : i < I.d) (j : Nat) (hj : j < 2 ^ I.τ) :
    I.dig i j < 2 ^ I.wd i ∧ ∀ v, v < 2 ^ I.wd i → I.fullV i v j = ind (I.dig i j) v := by
  obtain ⟨k₀, hk₀, hu⟩ := hU i hi j hj
  have hd : I.dig i j = k₀ := oneAt_unit hne _ k₀ (fun k hk => hu k (by omega)) _ hk₀ hu
  rw [hd]
  exact ⟨hk₀, fun v hv => hu v hv⟩

theorem dig_lt (hU : I.TU) (j : Nat) (hj : j < 2 ^ I.τ) : ∀ i, i < I.cs.length → I.dig i j < 2 ^ I.cs.getD i 0 :=
  fun i hi => (I.unit_at hne hU i hi j hj).1

theorem base_lt (hU : I.TU) (j : Nat) (hj : j < 2 ^ I.τ) : I.base j < 2 ^ I.κ :=
  baseOf_lt I.cs _ (I.dig_lt hne hU j hj)

/-- **The word indicator on one-hot digits** at a Boolean address: `[k = A_j + l]`. -/
theorem HB_eq (hd : 0 < I.d) (hU : I.TU) (j : Nat) (hj : j < 2 ^ I.τ) (l : Nat) (hl : l < 2 ^ I.wd 0)
    (hfit : I.base j + l < 2 ^ I.κ) (k : Nat) (hk : k < 2 ^ I.κ) :
    I.HB k l j = bitVal (decide (k = I.base j + l)) := by
  unfold HB
  rw [chain_psOf I.cs _ _ (fun i => I.dig i j) k (fun i hi v hv => (I.unit_at hne hU i hi j hj).2 v hv)]
  have hoh := oneHot_psOf (R := R) I.cs (SInst.offs l) (fun i => I.dig i j) k (fun i hi => ⟨I.dig_lt hne hU j hj i hi, by
    unfold SInst.offs
    split
    · rename_i h0; subst h0; exact hl
    · exact Nat.two_pow_pos _⟩)
  rw [TwistPorts.chainEntry_word _ hoh, base_psOf, offset_psOf, width_psOf, baseOf_offs]
  have hne' : I.cs ≠ [] := fun h => by unfold SInst.d at hd; rw [h] at hd; exact absurd hd (by decide)
  rw [if_neg hne']
  have hb : baseOf I.cs (fun i => I.dig i j) = I.base j := rfl
  rw [hb, if_pos (show I.base j + l < 2 ^ I.cs.sum from hfit), digitProd_psOf _ _ _ _ _ (show k < 2 ^ I.cs.sum from hk),
    Nat.mod_eq_of_lt (show I.base j + l < 2 ^ I.cs.sum from hfit)]
  simp only [bitVal]
  by_cases h : I.base j + l = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- **An overflow leaves a nonzero overflow entry.** -/
theorem OB_overflow (hd : 0 < I.d) (hU : I.TU) (j : Nat) (hj : j < 2 ^ I.τ) (hn : I.n ≤ 2 ^ I.wd 0)
    (hκ : I.wd 0 ≤ I.κ) (hover : 2 ^ I.κ ≤ I.base j + (I.n - 1)) :
    I.OB (I.base j + (I.n - 1) - 2 ^ I.κ) j ≠ zero := by
  have hb := I.base_lt hne hU j hj
  have hpk : 2 ^ I.wd 0 ≤ 2 ^ I.κ := Nat.pow_le_pow_right (by decide) hκ
  have hn1 : 1 ≤ I.n := Nat.two_pow_pos _
  have hk : I.base j + (I.n - 1) - 2 ^ I.κ < 2 ^ I.κ := by omega
  unfold OB
  rw [chain_psOf I.cs _ _ (fun i => I.dig i j) _ (fun i hi v hv => (I.unit_at hne hU i hi j hj).2 v hv)]
  have hoh := oneHot_psOf (R := R) I.cs (SInst.offs (I.n - 1)) (fun i => I.dig i j) (I.base j + (I.n - 1) - 2 ^ I.κ)
    (fun i hi => ⟨I.dig_lt hne hU j hj i hi, by
      unfold SInst.offs
      split
      · rename_i h0; subst h0; show I.n - 1 < 2 ^ I.wd 0; omega
      · exact Nat.two_pow_pos _⟩)
  rw [TwistPorts.chainEntry_eq_walk 1 _ hoh 0 (Nat.zero_le _), TwistPorts.walk_eq_digits, base_psOf, offset_psOf,
    width_psOf, baseOf_offs]
  have hne' : I.cs ≠ [] := fun h => by unfold SInst.d at hd; rw [h] at hd; exact absurd hd (by decide)
  rw [if_neg hne', Nat.add_zero]
  have hb' : baseOf I.cs (fun i => I.dig i j) = I.base j := rfl
  rw [hb']
  have hq : (I.base j + (I.n - 1)) / 2 ^ I.cs.sum = 1 := by
    have hpos : 0 < 2 ^ I.cs.sum := Nat.two_pow_pos _
    have h2 : I.base j + (I.n - 1) < 2 * 2 ^ I.cs.sum := by unfold SInst.κ at hb hover hpk; omega
    have : (I.base j + (I.n - 1)) / 2 ^ I.cs.sum < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
    have : 1 ≤ (I.base j + (I.n - 1)) / 2 ^ I.cs.sum := (Nat.le_div_iff_mul_le hpos).2 (by unfold SInst.κ at hover; omega)
    omega
  rw [if_pos hq, digitProd_psOf _ _ _ _ _ (show _ < 2 ^ I.cs.sum from hk)]
  have hm : (I.base j + (I.n - 1)) % 2 ^ I.cs.sum = I.base j + (I.n - 1) - 2 ^ I.κ := by
    unfold SInst.κ at *
    rw [Nat.mod_eq_sub_mod hover, Nat.mod_eq_of_lt (by omega)]
  rw [hm]
  simp [bitVal, hne]

/-! ## Good tables are a consistent trace -/

/-- The memory before cycle `j` from the increments: `init k + Σ_(j' < j) Σ_l [k = A_j' + l] inc(l, j')`. -/
def valsF (k j : Nat) : R :=
  add (I.init k) (sumTo (fun j' => sumTo (fun l => mul (bitVal (decide (k = I.base j' + l))) (I.incW l j')) I.n) j)

omit hne in
theorem sumTo_single_lt (g : Nat → R) (a n : Nat) (ha : a < n) (h : ∀ v, v < n → v ≠ a → g v = zero) :
    sumTo g n = g a := by
  have : sumTo g n = sumTo (fun v => if v = a then g a else zero) n :=
    sumTo_congr n (fun v hv => by
      by_cases hva : v = a
      · subst hva; simp
      · simp [hva, h v hv hva])
  rw [this, sumTo_single _ a (fun v hv => by simp [hv]) n ha]
  simp

omit hne in
theorem sumTo_lt_prefix (g : Nat → R) (j N : Nat) (hj : j ≤ N) :
    sumTo (fun j' => mul (bitVal (decide (j' < j))) (g j')) N = sumTo g j := by
  obtain ⟨m, rfl⟩ : ∃ m, N = j + m := ⟨N - j, by omega⟩
  rw [sumTo_split, sumTo_eq_zero m (fun i _ => by simp [bitVal, show ¬ (j + i < j) by omega, LawfulCommRing.zero_mul]),
    add_zero]
  exact sumTo_congr _ (fun i hi => by simp [bitVal, hi, one_mul])

theorem HB_all (hd : 0 < I.d) (hU : I.TU) (hn : I.n ≤ 2 ^ I.wd 0) (hfit : ∀ j, j < 2 ^ I.τ → I.base j + I.n - 1 < 2 ^ I.κ)
    (j : Nat) (hj : j < 2 ^ I.τ) (l : Nat) (hl : l < I.n) (k : Nat) (hk : k < 2 ^ I.κ) :
    I.HB k l j = bitVal (decide (k = I.base j + l)) :=
  I.HB_eq hne hd hU j hj l (by omega) (by have := hfit j hj; omega) k hk

theorem Vals_eq (hd : 0 < I.d) (hU : I.TU) (hn : I.n ≤ 2 ^ I.wd 0) (hfit : ∀ j, j < 2 ^ I.τ → I.base j + I.n - 1 < 2 ^ I.κ)
    (k : Nat) (hk : k < 2 ^ I.κ) (j : Nat) (hj : j ≤ 2 ^ I.τ) : I.Vals k j = I.valsF k j := by
  unfold Vals valsF
  congr 1
  rw [← sumTo_lt_prefix _ j (2 ^ I.τ) hj]
  apply sumTo_congr
  intro j' hj'
  congr 1
  apply sumTo_congr
  intro l hl
  rw [I.HB_all hne hd hU hn hfit j' hj' l hl k hk]

theorem Vread_eq (hd : 0 < I.d) (hU : I.TU) (hn : I.n ≤ 2 ^ I.wd 0) (hfit : ∀ j, j < 2 ^ I.τ → I.base j + I.n - 1 < 2 ^ I.κ)
    (j : Nat) (hj : j < 2 ^ I.τ) (l : Nat) (hl : l < I.n) : I.Vread l j = I.valsF (I.base j + l) j := by
  have hf : I.base j + l < 2 ^ I.κ := by have := hfit j hj; omega
  unfold Vread
  rw [sumTo_single_lt _ (I.base j + l) _ hf (fun k hk hkb => by
    rw [I.HB_all hne hd hU hn hfit j hj l hl k hk]; simp [bitVal, hkb, LawfulCommRing.zero_mul])]
  rw [I.HB_all hne hd hU hn hfit j hj l hl _ hf, I.Vals_eq hne hd hU hn hfit _ hf j (Nat.le_of_lt hj)]
  simp [bitVal, one_mul]

/-- **The memory before each cycle is the increments' sum** when every read is the tables'. -/
theorem memS_eq (hd : 0 < I.d) (hU : I.TU) (hn : I.n ≤ 2 ^ I.wd 0) (hfit : ∀ j, j < 2 ^ I.τ → I.base j + I.n - 1 < 2 ^ I.κ)
    (hR : I.TR) : ∀ j, j ≤ 2 ^ I.τ → ∀ k, k < 2 ^ I.κ → I.memS j k = I.valsF k j
  | 0, _, k, _ => by unfold memS valsF; rw [show sumTo _ 0 = zero from rfl, add_zero]
  | j + 1, hj, k, hk => by
    have hj' : j < 2 ^ I.τ := by omega
    have hsucc : I.valsF k (j + 1) = add (I.valsF k j)
        (sumTo (fun l => mul (bitVal (decide (k = I.base j + l))) (I.incW l j)) I.n) := by
      unfold valsF; rw [show ∀ g : Nat → R, sumTo g (j + 1) = add (sumTo g j) (g j) from fun _ => rfl, add_assoc]
    unfold memS
    rw [hsucc]
    by_cases hin : I.base j ≤ k ∧ k < I.base j + I.n
    · rw [if_pos hin]
      have hl : k - I.base j < I.n := by omega
      have hkb : k = I.base j + (k - I.base j) := by omega
      rw [hR _ hl j hj', I.Vread_eq hne hd hU hn hfit j hj' _ hl, ← hkb,
        sumTo_single _ (k - I.base j) (fun l hl' => by simp [bitVal, show ¬ (k = I.base j + l) by omega,
          LawfulCommRing.zero_mul]) _ hl]
      simp [bitVal, ← hkb, one_mul]
    · rw [if_neg hin, memS_eq hd hU hn hfit hR j (Nat.le_of_lt hj') k hk,
        sumTo_eq_zero _ (fun l hl => by simp [bitVal, show ¬ (k = I.base j + l) by omega, LawfulCommRing.zero_mul]),
        add_zero]

omit hne in
theorem wbp_bit (q : Nat) (hq : q < I.nb) : (I.wbp.getD q (0, 0)).2 < I.wd (I.wbp.getD q (0, 0)).1 := by
  have hm : I.wbp.getD q (0, 0) ∈ I.wbp := by rw [getD_lt _ _ _ hq]; exact List.getElem_mem hq
  generalize I.wbp.getD q (0, 0) = z at hm ⊢
  unfold wbp at hm
  split at hm
  case isFalse => exact absurd hm List.not_mem_nil
  obtain ⟨i, _, hmi⟩ := List.mem_flatMap.mp hm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hmi
  exact List.mem_range.mp ht

/-- **Good tables are a consistent port trace.** -/
theorem good_of_tables (hd : 0 < I.d) (hn : I.n ≤ 2 ^ I.wd 0) (h : I.TGood) : I.Good := by
  obtain ⟨hU, hL, hO, hR⟩ := h
  have hfit : ∀ j, j < 2 ^ I.τ → I.base j + I.n - 1 < 2 ^ I.κ := by
    intro j hj
    have hb := I.base_lt hne hU j hj
    rcases hO with hν | hO
    · have : I.n = 1 := by unfold SInst.n; rw [hν]
      omega
    · apply Classical.byContradiction
      intro hover
      have hκ : I.wd 0 ≤ I.κ := by have := I.off_wd_le 0 hd; unfold SInst.off at this; simpa using this
      have hn1 : 1 ≤ I.n := Nat.two_pow_pos _
      exact I.OB_overflow hne hd hU j hj hn hκ (by omega) (hO _ (by
        have : I.n - 1 < 2 ^ I.wd 0 := by omega
        have : 2 ^ I.wd 0 ≤ 2 ^ I.κ := Nat.pow_le_pow_right (by decide) hκ
        omega) j hj)
  refine ⟨hU, fun q hq j hj => ?_, hfit, fun j hj l hl => ?_⟩
  · rw [hL q hq j hj]
    have hc := wbp_lt I q hq
    have ht := I.wbp_bit q hq
    obtain ⟨hdl, hu⟩ := I.unit_at hne hU _ hc j hj
    have hbit : (I.base j).testBit (I.bitOf q) = (I.dig (I.wbp.getD q (0, 0)).1 j).testBit (I.wbp.getD q (0, 0)).2 :=
      testBit_baseOf I.cs (fun i => I.dig i j) (I.dig_lt hne hU j hj) _ hc _ ht
    rw [hbit]
    unfold bitT bitOfRow
    rw [sumTo_single_lt _ (I.dig (I.wbp.getD q (0, 0)).1 j) _ hdl (fun v hv hvd => by
      split
      · show I.fullV _ v j = zero; rw [hu v hv]; unfold ind; rw [if_neg hvd]
      · rfl)]
    show (if _ then I.fullV _ _ j else zero) = _
    rw [hu _ hdl]
    simp [ind, bitVal]
  · rw [hR l hl j hj, I.Vread_eq hne hd hU hn hfit j hj l hl,
      I.memS_eq hne hd hU hn hfit hR j (Nat.le_of_lt hj) _ (by have := hfit j hj; omega)]

end SInst

open V in
/-- **Soundness of the one-address Twist verifier with ports.** Over a field of characteristic 2,
for at least one digit, every digit at least one bit wide, `n ≤ 2^(w_0)` words a port, a row of
`rowUsed ≤ 2^rv` entries, stored digit entries that are bits and any prover strategy: if it is not
the case that every digit's full vector is a unit vector, the consumer's base bits are the base's,
every port fits in memory and every read is the memory before its cycle (`SInst.Good`), then the
challenge tuples on which `verify_shared_mode` accepts and every claim it returns holds on the
columns' extensions number at most `sharedErrorNumerator κ τ ν d rv L · |S|^(n - 1)`. -/
theorem twist_shared_sound {R : Type} [LawfulField R] [DecidableEq R] (I : SInst R) (h2 : Char2 R)
    (S : List R) (hS : S.Nodup) (node : Nat → R) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.redDeg + 1)) (hd : 0 < I.d) (hw : ∀ i, i < I.d → 0 < I.wd i)
    (hn : I.n ≤ 2 ^ I.wd 0) (hrv : I.rowUsed ≤ 2 ^ I.rv) (hb : I.Bits) (P : SProver R) (hbad : ¬ I.Good) :
    ((tuples S I.a7).filter (fun t => decide (Accepts I P node t ∧ ClaimsHold I P t))).length * S.length
      ≤ sharedErrorNumerator I.κ I.τ I.ν I.d I.rv I.L * S.length ^ I.a7 :=
  twist_shared_sound_tables I h2 S hS node h0 h1 hnd hd hw hn hrv hb P
    (fun h => hbad (I.good_of_tables (Ne.symm LawfulIntegralDomain.zero_ne_one) hd hn h))

end Shared

end Dsig.Piop.Twist
