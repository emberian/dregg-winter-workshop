-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.Types
import Dsig.Tooth

/-!
# Winning a slot, in integers

A key with the fraction `α` of the stake wins a slot with chance `φ(α) = 1 - (1 - f)^α`, with `f = 1/40`: `(39/40)^α` is the
chance that it does not. `Parameters` says why `f` is that small. Here a VRF output wins when its first word is below `thresholdValue stake total`, so
`missValue`, the words that do not win, stands for `2^64 · (39/40)^α`.

* `units`: the stake as `q` parts of `2^32`, rounded down.
* The chance to miss with one part is `u / 2^128`, `u = unitMiss`; with `q` parts it is `(u / 2^128)^q`. It is computed
  from the eight base-16 digits of `q`: a table entry for each, multiplied, keeping the high word (`missWord`).
* `slack = 128` words more are given to missing. They outweigh every rounding, and that is what makes the split law exact.

`φ` is concave, so the thresholds of two parts of a stake always add up to more than the threshold of the whole
(`tooth_thresholds_add_to_more`): two keys may both win. A slot has one block on a chain, and what must not grow is the
chance that *some* key of the holder wins. `split_never_gains` and `split_list_never_gains` say that it does not grow,
into however many keys the stake is split and with every rounding counted.
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg)

set_option autoImplicit false

/-! ## Definitions -/

/-- `2^128 · (39/40)^(1/2^32)`, rounded down. -/
def unitMiss : Nat := 340282366918932580057896262078125887136

/-- `g^d / 2^(128 (d-1))`, rounding down at each multiplication. -/
def powDown (g : Nat) : Nat → Nat
  | 0 => 2 ^ 128
  | d + 1 => powDown g d * g / 2 ^ 128

/-- The chance to miss with `16^j` parts, over `2^128`. -/
def digitMiss : Nat → Nat
  | 0 => unitMiss
  | j + 1 => powDown (digitMiss j) 16

/-- The chance to miss with `d · 16^j` parts, over `2^64`; one word less than all for `d = 0`. -/
def missEntry (j d : Nat) : Nat := if d = 0 then 2 ^ 64 - 1 else powDown (digitMiss j) d / 2 ^ 64

/-- The `j`-th base-16 digit. -/
def digit (q j : Nat) : Nat := q / 16 ^ j % 16

/-- The product over digits `0 … j`, high words only. -/
def missFold (q : Nat) : Nat → Nat
  | 0 => missEntry 0 (digit q 0)
  | j + 1 => missFold q j * missEntry (j + 1) (digit q (j + 1)) / 2 ^ 64

def missWord (q : Nat) : Nat := missFold q 7

/-- The stake in parts of `2^32`. The divisor is `total + 1`, so that the whole stake is below `2^32` parts. -/
def units (stake total : Nat) : Nat := stake * 2 ^ 32 / (total + 1)

def slack : Nat := 128

def thresholdOfUnits (q : Nat) : Nat := if q = 0 then 0 else 2 ^ 64 - slack - missWord q

/-- How many of the `2^64` first words win a slot. -/
def thresholdValue (stake total : Nat) : Nat := thresholdOfUnits (units stake total)

/-- How many do not. -/
def missValue (stake total : Nat) : Nat := 2 ^ 64 - thresholdValue stake total

/-- The VRF output wins the slot. -/
def wins (vrfOut : Dg) (stake total : Nat) : Bool := decide (vrfOut.a.toNat < thresholdValue stake total)

/-- The entries as the circuit reads them: a row for each digit's place. -/
def missTable : List (List Nat) := (List.range 8).map fun j => (List.range 16).map (missEntry j)

/-! ## Rounding down, with its error

`Near S u D x n e`: `x / S` is `(u / D)^n` from below, by at most `e / S`. -/

def Near (S u D x n e : Nat) : Prop := x * D ^ n ≤ u ^ n * S ∧ u ^ n * S ≤ (x + e) * D ^ n

section Near
variable {S u D x y m n e e' : Nat}

theorem Near.mul (hx : Near S u D x m e) (hy : Near S u D y n e') (hu : u ≤ D) (hS : 0 < S) (hxS : x ≤ S) :
    Near S u D (x * y / S) (m + n) (e + e' + 1) := by
  obtain ⟨a1, a2⟩ := hx
  obtain ⟨b1, b2⟩ := hy
  have hQ : u ^ n ≤ D ^ n := Nat.pow_le_pow_left hu n
  have hz : x * y / S * S ≤ x * y := Nat.div_mul_le_self _ _
  have hz' : x * y ≤ x * y / S * S + S := Nat.le_of_lt (Nat.lt_div_mul_add hS)
  unfold Near
  rw [Nat.pow_add, Nat.pow_add]
  generalize u ^ m = A at *; generalize u ^ n = B at *; generalize D ^ m = P at *; generalize D ^ n = Q at *
  generalize x * y / S = z at *
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hS
    calc z * (P * Q) * S = (z * S) * (P * Q) := by ac_rfl
      _ ≤ (x * y) * (P * Q) := Nat.mul_le_mul_right _ hz
      _ = (x * P) * (y * Q) := by ac_rfl
      _ ≤ (A * S) * (B * S) := Nat.mul_le_mul a1 b1
      _ = A * B * S * S := by ac_rfl
  · apply Nat.le_of_mul_le_mul_right _ hS
    calc A * B * S * S = (A * S) * (B * S) := by ac_rfl
      _ ≤ ((x + e) * P) * (B * S) := Nat.mul_le_mul_right _ a2
      _ = x * P * (B * S) + e * P * S * B := by rw [Nat.add_mul, Nat.add_mul]; congr 1; ac_rfl
      _ ≤ x * P * ((y + e') * Q) + e * P * S * Q :=
          Nat.add_le_add (Nat.mul_le_mul_left _ b2) (Nat.mul_le_mul_left _ hQ)
      _ = (x * y + x * e' + e * S) * (P * Q) := by grind
      _ ≤ (z * S + S + S * e' + e * S) * (P * Q) :=
          Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_right e' hxS; omega)
      _ = (z + (e + e' + 1)) * (P * Q) * S := by grind

/-- To a coarser scale. -/
theorem Near.coarsen {K : Nat} (hx : Near (S * K) u D x n e) (hK : 0 < K) (he : e ≤ K) :
    Near S u D (x / K) n 2 := by
  obtain ⟨a1, a2⟩ := hx
  have h1 : x / K * K ≤ x := Nat.div_mul_le_self _ _
  have h2 : x ≤ x / K * K + K := Nat.le_of_lt (Nat.lt_div_mul_add hK)
  unfold Near
  generalize x / K = z at *; generalize u ^ n = A at *; generalize D ^ n = P at *
  constructor <;> apply Nat.le_of_mul_le_mul_right _ hK
  · calc z * P * K = z * K * P := by ac_rfl
      _ ≤ x * P := Nat.mul_le_mul_right _ h1
      _ ≤ A * (S * K) := a1
      _ = A * S * K := by ac_rfl
  · calc A * S * K = A * (S * K) := by ac_rfl
      _ ≤ (x + e) * P := a2
      _ ≤ (z * K + K + K) * P := Nat.mul_le_mul_right _ (by omega)
      _ = (z + 2) * P * K := by grind

end Near

/-! ## The table -/

theorem unitMiss_le : unitMiss ≤ 2 ^ 128 := by decide

theorem powDown_le {g : Nat} (hg : g ≤ 2 ^ 128) (d : Nat) : powDown g d ≤ 2 ^ 128 := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.div_le_of_le_mul (Nat.mul_le_mul ih hg)

theorem digitMiss_le (j : Nat) : digitMiss j ≤ 2 ^ 128 := by
  cases j with
  | zero => exact unitMiss_le
  | succ j => exact powDown_le (digitMiss_le j) 16

/-- `d` factors, each with error `e`, one more at each multiplication. -/
theorem powDown_near {u D g n e : Nat} (hu : u ≤ D) (hg : g ≤ 2 ^ 128) (h : Near (2 ^ 128) u D g n e) (d : Nat) :
    Near (2 ^ 128) u D (powDown g d) (d * n) (d * (e + 1)) := by
  induction d with
  | zero => simp [Near, powDown]
  | succ d ih =>
    have := ih.mul h hu (Nat.two_pow_pos 128) (powDown_le hg d)
    have e1 : (d + 1) * n = d * n + n := Nat.succ_mul d n
    have e2 : (d + 1) * (e + 1) = d * (e + 1) + e + 1 := by rw [Nat.succ_mul]; omega
    rw [e1, e2]; exact this

theorem Near.weaken {S u D x n e e' : Nat} (h : Near S u D x n e) (he : e ≤ e') : Near S u D x n e' :=
  ⟨h.1, Nat.le_trans h.2 (Nat.mul_le_mul_right _ (by omega))⟩

theorem Near.le {S u D x n e : Nat} (h : Near S u D x n e) (hu : u ≤ D) (hD : 0 < D) : x ≤ S := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := n) hD)
  exact Nat.le_trans h.1 (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu n))

theorem digitMiss_near (j : Nat) :
    Near (2 ^ 128) unitMiss (2 ^ 128) (digitMiss j) (16 ^ j) (2 * 16 ^ j - 2) := by
  induction j with
  | zero => simp [Near, digitMiss]
  | succ j ih =>
    have h := powDown_near unitMiss_le (digitMiss_le j) ih 16
    have e : 16 ^ (j + 1) = 16 * 16 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    have := Nat.pow_pos (n := j) (show 0 < 16 by decide)
    rw [e]; exact h.weaken (by omega)

theorem missEntry_near {j d : Nat} (hj : j < 8) (hd : d < 16) :
    Near (2 ^ 64) unitMiss (2 ^ 128) (missEntry j d) (d * 16 ^ j) 2 := by
  unfold missEntry
  split
  · subst d; simp [Near]
  · have h := powDown_near unitMiss_le (digitMiss_le j) (digitMiss_near j) d
    have h16 : 16 ^ j ≤ 16 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have pos := Nat.pow_pos (n := j) (show 0 < 16 by decide)
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl] at h ⊢
    refine h.coarsen (Nat.two_pow_pos 64) (Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hd) ?_)
      (show 16 * 2 ^ 33 ≤ 2 ^ 64 by decide))
    omega

theorem missFold_near (q : Nat) {j : Nat} (hj : j < 8) :
    Near (2 ^ 64) unitMiss (2 ^ 128) (missFold q j) (q % 16 ^ (j + 1)) (3 * j + 2) := by
  induction j with
  | zero => simpa [missFold, digit] using missEntry_near (d := q % 16) hj (Nat.mod_lt _ (by decide))
  | succ j ih =>
    have h1 := ih (by omega)
    have h := h1.mul (missEntry_near (d := digit q (j + 1)) hj (Nat.mod_lt _ (by decide))) unitMiss_le
      (Nat.two_pow_pos 64) (h1.le unitMiss_le (Nat.two_pow_pos 128))
    have e : q % 16 ^ (j + 1 + 1) = q % 16 ^ (j + 1) + digit q (j + 1) * 16 ^ (j + 1) := by
      rw [Nat.pow_succ 16 (j + 1), Nat.mod_mul, digit, Nat.mul_comm (16 ^ (j + 1))]
    rw [e]; exact h.weaken (by omega)

/-- What the circuit computes: `(u / 2^128)^q` from below, by less than 24 words of `2^64`. -/
theorem missWord_near {q : Nat} (hq : q < 2 ^ 32) : Near (2 ^ 64) unitMiss (2 ^ 128) (missWord q) q 23 := by
  have h := missFold_near q (j := 7) (by decide)
  rwa [show (16 : Nat) ^ (7 + 1) = 2 ^ 32 from rfl, Nat.mod_eq_of_lt hq] at h

/-- `2^32` parts, the whole stake, miss 39 slots in 40, to within `2^-94`. -/
theorem whole_stake_misses :
    Near (2 ^ 128) unitMiss (2 ^ 128) (digitMiss 8) (2 ^ 32) (2 ^ 33) ∧
      39 * 2 ^ 128 ≤ 40 * (digitMiss 8 + 2 ^ 34) ∧ 40 * digitMiss 8 ≤ 39 * 2 ^ 128 := by
  refine ⟨(digitMiss_near 8).weaken (by decide), ?_, ?_⟩ <;> decide +kernel

/-! ## Inequalities between powers -/

theorem pow_ge_of_near {S u D x N e : Nat} (h : Near S u D x N e) (hx : 2 * S ≤ 5 * x) (hu : u ≤ D) (hS : 0 < S)
    (hu0 : 0 < u) {q : Nat} (hq : q ≤ N) : 2 * D ^ q ≤ 5 * u ^ q := by
  obtain ⟨k, rfl⟩ : ∃ k, N = q + k := ⟨N - q, by omega⟩
  have h1 := h.1
  have hk : u ^ k ≤ D ^ k := Nat.pow_le_pow_left hu k
  have hp : 0 < D ^ k := Nat.pow_pos (Nat.lt_of_lt_of_le hu0 hu)
  rw [Nat.pow_add, Nat.pow_add] at h1
  generalize D ^ q = P at *; generalize u ^ q = A at *; generalize D ^ k = K at *; generalize u ^ k = L at *
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hS)
  calc 2 * P * (K * S) = 2 * S * (P * K) := by ac_rfl
    _ ≤ 5 * x * (P * K) := Nat.mul_le_mul_right _ hx
    _ = 5 * (x * (P * K)) := by ac_rfl
    _ ≤ 5 * (A * L * S) := Nat.mul_le_mul_left _ h1
    _ ≤ 5 * (A * K * S) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk))
    _ = 5 * A * (K * S) := by ac_rfl

/-- At most the whole stake misses at least two slots in five. -/
theorem miss_ge {q : Nat} (hq : q ≤ 2 ^ 32) : 2 * (2 ^ 128) ^ q ≤ 5 * unitMiss ^ q :=
  pow_ge_of_near whole_stake_misses.1
    (by have := whole_stake_misses.2.1; omega) unitMiss_le (Nat.two_pow_pos _) (by decide) hq

/-- One part more lowers the value by more than its error. -/
theorem near_step {S u D x x' q q' : Nat} (h : Near S u D x q 23) (h' : Near S u D x' q' 23) (hq : q < q')
    (hu : u ≤ D) (hu0 : 0 < u) (low : 2 * D ^ q ≤ 5 * u ^ q) (gap : 120 * D + 2 * S * u ≤ 2 * S * D) : x' < x := by
  obtain ⟨k, rfl⟩ : ∃ k, q' = q + 1 + k := ⟨q' - (q + 1), by omega⟩
  have hD : 0 < D := Nat.lt_of_lt_of_le hu0 hu
  have h1 := h'.1
  have h2 := h.2
  have hk : u ^ k ≤ D ^ k := Nat.pow_le_pow_left hu k
  have hp : 0 < D ^ k := Nat.pow_pos hD
  have hP : 0 < D ^ q := Nat.pow_pos hD
  simp only [Nat.pow_add, Nat.pow_one] at h1
  generalize D ^ q = P at *; generalize u ^ q = A at *; generalize D ^ k = K at *; generalize u ^ k = L at *
  have h3 : x' * (P * D) ≤ A * u * S := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc x' * (P * D) * K = x' * (P * D * K) := by ac_rfl
      _ ≤ A * u * L * S := h1
      _ ≤ A * u * K * S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)
      _ = A * u * S * K := by ac_rfl
  -- `A · S · (D - u)` is at least `24 · P · D`
  have h4 : 24 * (P * D) + A * u * S ≤ A * S * D := by
    obtain ⟨g, rfl⟩ : ∃ g, D = u + g := ⟨D - u, by omega⟩
    have hg : 60 * (u + g) ≤ S * g := by
      have : 2 * S * (u + g) = 2 * S * u + 2 * (S * g) := by grind
      omega
    have : 5 * (24 * (P * (u + g))) ≤ 5 * (A * (S * g)) := by
      calc 5 * (24 * (P * (u + g))) = 2 * P * (60 * (u + g)) := by grind
        _ ≤ 5 * A * (S * g) := Nat.mul_le_mul low hg
        _ = 5 * (A * (S * g)) := by ac_rfl
    have e : A * S * (u + g) = A * u * S + A * (S * g) := by grind
    omega
  have h5 : A * S * D ≤ (x + 23) * (P * D) := by
    calc A * S * D ≤ (x + 23) * P * D := Nat.mul_le_mul_right _ h2
      _ = _ := by ac_rfl
  have h6 : (x' + 24) * (P * D) ≤ (x + 23) * (P * D) := by rw [Nat.add_mul]; omega
  have := Nat.le_of_mul_le_mul_right h6 (Nat.mul_pos hP hD)
  omega

theorem missWord_strict {q q' : Nat} (h : q < q') (hq : q' < 2 ^ 32) : missWord q' < missWord q :=
  near_step (missWord_near (by omega)) (missWord_near hq) h unitMiss_le (by decide) (miss_ge (by omega)) (by decide)

/-- A key with stake leaves room for the slack. -/
theorem missWord_room {q : Nat} (h : 0 < q) (hq : q < 2 ^ 32) : missWord q + slack < 2 ^ 64 := by
  have h1 : missWord 1 + slack < 2 ^ 64 := by decide +kernel
  rcases Nat.eq_or_lt_of_le (show 1 ≤ q from h) with rfl | h'
  · exact h1
  · have := missWord_strict h' hq; omega

/-! ## The threshold -/

theorem units_lt {stake total : Nat} (h : stake ≤ total) : units stake total < 2 ^ 32 :=
  Nat.div_lt_of_lt_mul (by omega)

theorem units_mono {a b total : Nat} (h : a ≤ b) : units a total ≤ units b total :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

theorem units_add (a b total : Nat) : units a total + units b total ≤ units (a + b) total := by
  unfold units
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem units_zero (total : Nat) : units 0 total = 0 := by simp [units]

/-- An unstaked key wins nothing. -/
theorem threshold_zero (total : Nat) : thresholdValue 0 total = 0 := by simp [thresholdValue, thresholdOfUnits, units_zero]

theorem unstaked_never_wins (vrfOut : Dg) (total : Nat) : wins vrfOut 0 total = false := by
  simp [wins, threshold_zero]

theorem threshold_lt (stake total : Nat) : thresholdValue stake total < 2 ^ 64 := by
  unfold thresholdValue thresholdOfUnits slack; split <;> omega

/-- Each part of `2^32` more wins strictly more. -/
theorem thresholdOfUnits_strict {q q' : Nat} (h : q < q') (hq : q' < 2 ^ 32) :
    thresholdOfUnits q < thresholdOfUnits q' := by
  have r' := missWord_room (by omega) hq
  unfold thresholdOfUnits
  rw [ite_eq_right (by omega : ¬ q' = 0)]
  split
  · omega
  · have := missWord_strict h hq; omega

/-- **More stake, no fewer wins.** -/
theorem threshold_mono {a b total : Nat} (h : a ≤ b) (hb : b ≤ total) : thresholdValue a total ≤ thresholdValue b total := by
  rcases Nat.eq_or_lt_of_le (units_mono (total := total) h) with e | e
  · simp [thresholdValue, e]
  · exact Nat.le_of_lt (thresholdOfUnits_strict e (units_lt hb))

/-- The words that do not win, over `2^64`, are `(u / 2^128)^q` from above, by at most the slack. -/
theorem miss_accuracy {stake total : Nat} (h : stake ≤ total) :
    let q := units stake total
    unitMiss ^ q * 2 ^ 64 ≤ missValue stake total * (2 ^ 128) ^ q ∧
      missValue stake total * (2 ^ 128) ^ q ≤ unitMiss ^ q * 2 ^ 64 + slack * (2 ^ 128) ^ q := by
  intro q
  have hq : q < 2 ^ 32 := units_lt h
  unfold missValue thresholdValue thresholdOfUnits
  change _ ≤ (2 ^ 64 - if q = 0 then 0 else 2 ^ 64 - slack - missWord q) * _ ∧
    (2 ^ 64 - if q = 0 then 0 else 2 ^ 64 - slack - missWord q) * _ ≤ _
  split
  · rename_i e; rw [e]; simp
  · have r := missWord_room (q := q) (by omega) hq
    obtain ⟨n1, n2⟩ := missWord_near hq
    rw [show 2 ^ 64 - (2 ^ 64 - slack - missWord q) = missWord q + slack by omega]
    refine ⟨Nat.le_trans n2 (Nat.mul_le_mul_right _ (by unfold slack; omega)), ?_⟩
    rw [Nat.add_mul]; omega

/-! ## Splitting a stake -/

theorem four_mul_le_square (x y : Nat) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  rcases Nat.le_total x y with h | h <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  · have : (x + (x + k)) * (x + (x + k)) = 4 * (x * (x + k)) + k * k := by grind
    omega
  · have : (y + k + y) * (y + k + y) = 4 * ((y + k) * y) + k * k := by grind
    omega

/-- Two approximations from below with error 23 and slack 128 multiply to more than the slackened product. -/
theorem split_core {S A P B Q a b c : Nat} (ha : A * S ≤ (a + 23) * P) (hb : B * S ≤ (b + 23) * Q)
    (hc : c * (P * Q) ≤ A * B * S) (hP : 0 < P) (hQ : 0 < Q) (half : 2 * (P * Q) ≤ 5 * (A * B)) :
    S * (c + 128) ≤ (a + 128) * (b + 128) := by
  have cross : 128 * (P * Q) ≤ 105 * (A * Q + B * P) := by
    have sq := four_mul_le_square (A * Q) (B * P)
    have e : A * Q * (B * P) = A * B * (P * Q) := by ac_rfl
    have h1 : 2 * (P * Q * (P * Q)) ≤ 5 * (A * B * (P * Q)) := by
      calc _ = 2 * (P * Q) * (P * Q) := by ac_rfl
        _ ≤ 5 * (A * B) * (P * Q) := Nat.mul_le_mul_right _ half
        _ = _ := by ac_rfl
    rw [e] at sq
    generalize A * Q + B * P = w at *; generalize P * Q = Z at *; generalize A * B * Z = V at *
    refine Nat.le_of_not_lt fun h => ?_
    have h2 := Nat.mul_self_lt_mul_self h
    have e1 : 105 * w * (105 * w) = 11025 * (w * w) := by grind
    have e2 : 128 * Z * (128 * Z) = 16384 * (Z * Z) := by grind
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hP hQ)
  have h3 : A * S + 105 * P ≤ (a + 128) * P := by
    have : (a + 128) * P = (a + 23) * P + 105 * P := by rw [← Nat.add_mul]
    omega
  have h4 : B * S + 105 * Q ≤ (b + 128) * Q := by
    have : (b + 128) * Q = (b + 23) * Q + 105 * Q := by rw [← Nat.add_mul]
    omega
  calc S * (c + 128) * (P * Q) = S * (c * (P * Q)) + S * (128 * (P * Q)) := by grind
    _ ≤ S * (A * B * S) + S * (105 * (A * Q + B * P)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hc) (Nat.mul_le_mul_left _ cross)
    _ ≤ S * (A * B * S) + S * (105 * (A * Q + B * P)) + 105 * 105 * (P * Q) := Nat.le_add_right _ _
    _ = (A * S + 105 * P) * (B * S + 105 * Q) := by grind
    _ ≤ (a + 128) * P * ((b + 128) * Q) := Nat.mul_le_mul h3 h4
    _ = (a + 128) * (b + 128) * (P * Q) := by ac_rfl

theorem missValue_le (stake total : Nat) : missValue stake total ≤ 2 ^ 64 := Nat.sub_le _ _

theorem missValue_of_units {stake total : Nat} (h : stake ≤ total) (h0 : 0 < units stake total) :
    missValue stake total = missWord (units stake total) + 128 := by
  have := missWord_room h0 (units_lt h)
  unfold missValue thresholdValue thresholdOfUnits
  rw [ite_eq_right (by omega)]; unfold slack at *; omega

theorem missValue_of_no_units {stake total : Nat} (h : units stake total = 0) : missValue stake total = 2 ^ 64 := by
  simp [missValue, thresholdValue, thresholdOfUnits, h]

theorem missValue_anti {a b total : Nat} (h : a ≤ b) (hb : b ≤ total) : missValue b total ≤ missValue a total := by
  have := threshold_mono h hb; unfold missValue; omega

/-- **Splitting a stake never gains.** Of the `2^64 · 2^64` pairs of first words of two keys, those that win for neither
are at least the fraction that does not win for one key with the whole stake. So the chance that some key of the holder
wins a slot is not raised by splitting, with every rounding of the integer computation counted. -/
theorem split_never_gains {a b total : Nat} (h : a + b ≤ total) :
    2 ^ 64 * missValue (a + b) total ≤ missValue a total * missValue b total := by
  have hab := units_add a b total
  rcases Nat.eq_zero_or_pos (units a total) with ha | ha
  · rw [missValue_of_no_units ha]; exact Nat.mul_le_mul_left _ (missValue_anti (by omega) h)
  rcases Nat.eq_zero_or_pos (units b total) with hb | hb
  · rw [missValue_of_no_units hb, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (missValue_anti (by omega) h)
  rw [missValue_of_units h (by omega), missValue_of_units (by omega) ha, missValue_of_units (by omega) hb]
  have hq := units_lt h
  have na := missWord_near (units_lt (show a ≤ total by omega))
  have nb := missWord_near (units_lt (show b ≤ total by omega))
  generalize units a total = q at *; generalize units b total = r at *; generalize units (a + b) total = t at *
  have hm : missWord t ≤ missWord (q + r) := by
    rcases Nat.eq_or_lt_of_le hab with e | e
    · exact e ▸ Nat.le_refl _
    · exact Nat.le_of_lt (missWord_strict e hq)
  have nc := (missWord_near (show q + r < 2 ^ 32 by omega)).1
  have half := miss_ge (show q + r ≤ 2 ^ 32 by omega)
  rw [Nat.pow_add, Nat.pow_add] at nc half
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm _))
    (split_core na.2 nb.2 nc (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.pow_pos (Nat.two_pow_pos _)) half)

/-- **Into any number of keys.** Of the tuples of first words, one for each key, those that win for no key are at least
the fraction that does not win for one key with the whole stake. -/
theorem split_list_never_gains (stakes : List Nat) {total : Nat} (h : stakes.sum ≤ total) :
    (2 ^ 64) ^ stakes.length * missValue stakes.sum total ≤
      2 ^ 64 * (stakes.map fun s => missValue s total).foldr (· * ·) 1 := by
  induction stakes with
  | nil => simpa using missValue_le 0 total
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, List.foldr_cons] at h ⊢
    have h1 := split_never_gains h
    have h2 := ih (by omega)
    generalize (l.map fun s => missValue s total).foldr (· * ·) 1 = R at *
    rw [Nat.pow_succ]
    generalize (2 ^ 64) ^ l.length = K at *
    calc K * 2 ^ 64 * missValue (a + l.sum) total = K * (2 ^ 64 * missValue (a + l.sum) total) := by ac_rfl
      _ ≤ K * (missValue a total * missValue l.sum total) := Nat.mul_le_mul_left _ h1
      _ = missValue a total * (K * missValue l.sum total) := by ac_rfl
      _ ≤ missValue a total * (2 ^ 64 * R) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ 64 * (missValue a total * R) := by ac_rfl

/-! ## What goes wrong otherwise -/

/-- **Rounding up.** On an 8-bit word, `⌈256 · s / 1000⌉` gives a stake of 2 one winning word, and each stake of 1 one as
well. The holder of 2 misses 255 of 256 with one key, and `255 · 255` of `256 · 256` with two. -/
#tooth tooth_rounding_up_pays_for_splitting :
    let up := fun s => (256 * s + 999) / 1000
    (256 - up 1) * (256 - up 1) < 256 * (256 - up 2) := by decide

/-- **The sum of the thresholds is not the measure.** Two halves of the stake have thresholds adding up to more than the
threshold of the whole, and still win a slot between them no more often. -/
#tooth tooth_thresholds_add_to_more :
    thresholdValue 1000 1000 < thresholdValue 500 1000 + thresholdValue 500 1000 ∧
      2 ^ 64 * missValue 1000 1000 ≤ missValue 500 1000 * missValue 500 1000 := by decide +kernel

#assert_std_axioms split_never_gains split_list_never_gains threshold_mono thresholdOfUnits_strict miss_accuracy
  whole_stake_misses unstaked_never_wins tooth_rounding_up_pays_for_splitting tooth_thresholds_add_to_more

end PanZk.Zkvm.Samasika
