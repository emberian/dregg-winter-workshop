-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.MarginOdds

/-!
# The margins, in numbers

`MarginOdds` bounds the draws on which a margin fails from the odds of a slot, a Chernoff parameter `E / Y` and a
certificate `v`, `L` for the recurrence of the isolated honest slots. Here those are found and the bounds evaluated.

* `oddsPL`, `oddsPH`, `oddsDP`, `oddsPA`: the odds of a slot for a stake table of which the honest keys, at most `K`
  of them, hold `num / den` (`Share.odds`), computed from the threshold table of `VrfThreshold`.
* `findCert`: a certificate, by iterating the recurrence on a vector until it settles and searching `Y` for the
  smallest factor a slot. Nothing rests on it: what it returns is pasted as a literal and `Cert` is checked by the
  kernel. Run it again when the threshold table or the stake fractions change.
* `rare_of_le`, `final_of`, `race_of`: from a bound of `MarginOdds` and one comparison of numbers to
  `failures · 2^bits ≤ draws`.
-/

namespace PanZk.Zkvm.Samasika

set_option autoImplicit false

/-! ## The odds of a slot from the stake table -/

/-- At most `K` honest keys. -/
def oddsDP (K : Nat) : Nat := 2 ^ 64 - 320 * K
/-- Some honest key wins a slot with chance at least `oddsPL / oddsDP`. -/
def oddsPL (num den K : Nat) : Nat := oddsDP K - (missWord (shareUnits num den K) + 23)
/-- And at most `oddsPH / oddsDP`: no more than one key with the whole stake. -/
def oddsPH : Nat := thresholdOfUnits (2 ^ 32 - 1)
/-- Some key off the rules wins a slot with chance at most `oddsPA / 2^64`. -/
def oddsPA (num den : Nat) : Nat := thresholdOfUnits ((den - num) * 2 ^ 32 / den)

theorem Share.slotOdds {hs os : List Nat} {total num den K : Nat} (sh : Share hs os total num den K)
    (hnum : 0 < num) (hnd : num ≤ den) (hK : oddsPH ≤ oddsDP K) :
    SlotOdds hs os total (oddsPL num den K) oddsPH (oddsDP K) (oddsPA num den) (2 ^ 64) :=
  sh.odds hnum hnd hK

/-! ## Finding a certificate -/

/-- One draw of the recurrence at the chance `P / DP` of a hit, from state `c`, `DP` times too large. -/
def certRow (Δ Y E P DP : Nat) (v : List Nat) (c : Nat) : Nat :=
  P * ((if Δ ≤ c + 1 then Y else E) * v.getD 0 1) + (DP - P) * (E * v.getD (nxt Δ c) 1)

/-- The recurrence at the worse end of the interval, scaled back to a largest entry of `2^scale`. -/
def certStep (Δ Y E PL PH DP scale : Nat) (v : List Nat) : List Nat :=
  let w := (List.range Δ).map fun c => max (certRow Δ Y E PL DP v c) (certRow Δ Y E PH DP v c)
  let m := w.foldl max 1
  w.map fun x => x * 2 ^ scale / m + 1

def certVec (Δ Y E PL PH DP scale : Nat) : Nat → List Nat
  | 0 => List.replicate Δ (2 ^ scale)
  | fuel + 1 => certStep Δ Y E PL PH DP scale (certVec Δ Y E PL PH DP scale fuel)

/-- The least `L` for which the vector is a certificate. -/
def certL (Δ Y E PL PH DP : Nat) (v : List Nat) : Nat :=
  (List.range Δ).foldl (fun acc c =>
    let vc := v.getD c 1
    max acc (max ((certRow Δ Y E PL DP v c + vc - 1) / vc) ((certRow Δ Y E PH DP v c + vc - 1) / vc))) 0

/-- A certificate for `Y`: the vector and its `L`. -/
def certFor (Δ Y E PL PH DP scale fuel : Nat) : List Nat × Nat :=
  let v := certVec Δ Y E PL PH DP scale fuel
  (v, certL Δ Y E PL PH DP v)

/-- `Y` between `lo` and `hi` with the smallest factor a slot `L · R / (DP · E · DA · Y)`, by ternary search. -/
def findY (Δ E PL PH DP PA DA scale fuel : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, hi => (lo + hi) / 2
  | steps + 1, lo, hi =>
    let m1 := lo + (hi - lo) / 3
    let m2 := hi - (hi - lo) / 3
    let r1 := (certFor Δ m1 E PL PH DP scale fuel).2 * (PA * E + (DA - PA) * m1)
    let r2 := (certFor Δ m2 E PL PH DP scale fuel).2 * (PA * E + (DA - PA) * m2)
    if r1 * m2 < r2 * m1 then findY Δ E PL PH DP PA DA scale fuel steps lo m2
    else findY Δ E PL PH DP PA DA scale fuel steps m1 hi

/-- `(Y, v, L, m0)` for the odds and the delay; `m0` is the least entry of `v`. -/
def findCert (Δ E PL PH DP PA DA scale fuel steps : Nat) : Nat × List Nat × Nat × Nat :=
  let Y := findY Δ E PL PH DP PA DA scale fuel steps 1 E
  let c := certFor Δ Y E PL PH DP scale fuel
  (Y, c.1, c.2, c.1.foldl min (c.1.getD 0 1))

/-- The slots after which the bound of `short_margins_fail_le` is below `2^-bits`: the least `k` from `lo` up to
`lo + span`, by bisection. -/
def finalAfter (Δ Y E DP PA DA L m0 v0 bits : Nat) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | steps + 1, lo, hi =>
    let k := (lo + hi) / 2
    let D := DP * E * (DA * Y)
    let Nm := L * (PA * E + (DA - PA) * Y)
    if v0 * (DP * E) ^ (2 * Δ - 1) * Nm ^ (k + 1) * D ^ 2 * 2 ^ bits ≤
        L ^ (2 * Δ - 1) * m0 * (D - Nm) ^ 2 * D ^ (k + 1)
    then finalAfter Δ Y E DP PA DA L m0 v0 bits steps lo k
    else finalAfter Δ Y E DP PA DA L m0 v0 bits steps (k + 1) hi

/-! ## From a bound to `2^-bits` -/

theorem rare_of_le {F A B Om c : Nat} (h : F * A ≤ B * Om) (hc : B * c ≤ A) (hA : 0 < A) : F * c ≤ Om := by
  apply Nat.le_of_mul_le_mul_right _ hA
  calc F * c * A = F * A * c := by ac_rfl
    _ ≤ B * Om * c := Nat.mul_le_mul_right _ h
    _ = B * c * Om := by ac_rfl
    _ ≤ A * Om := Nat.mul_le_mul_right _ hc
    _ = Om * A := Nat.mul_comm _ _

section Final
variable {hs os : List Nat} {total PL PH DP PA DA : Nat}

/-- **Final after `k` slots, but for `2^-bits` of the draws.** One comparison of numbers turns
`short_margins_fail_le` into: on all but `2^-bits` of the draws, every `ShortRangeMargin` with the fork point before
slot `b` and the reader at `b + k` or later holds, whatever `b` and the horizon. -/
theorem final_of (odds : SlotOdds hs os total PL PH DP PA DA) {Δ Y E L m0 : Nat} {v : Nat → Nat}
    (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) {k bits : Nat} (hk : 2 * Δ ≤ k + 2)
    (hlam : L * (PA * E + (DA - PA) * Y) ≤ DP * E * (DA * Y))
    (num : v 0 * (DP * E) ^ (2 * Δ - 1) * (L * (PA * E + (DA - PA) * Y)) ^ (k + 1) * (DP * E * (DA * Y)) ^ 2 *
        2 ^ bits ≤
      (L ^ (2 * Δ - 1) * m0) * (DP * E * (DA * Y) - L * (PA * E + (DA - PA) * Y)) ^ 2 *
        (DP * E * (DA * Y)) ^ (k + 1))
    (pos : 0 < (L ^ (2 * Δ - 1) * m0) * (DP * E * (DA * Y) - L * (PA * E + (DA - PA) * Y)) ^ 2 *
      (DP * E * (DA * Y)) ^ (k + 1)) (b N : Nat) :
    failures (draws hs.length os.length N)
        (fun ω => ∀ t₀ now, t₀ < b → b + k ≤ now → now < N →
          ShortRangeMargin (producersOf hs os ω) total Δ t₀ now) * 2 ^ bits ≤
      (draws hs.length os.length N).length := by
  have hpos : 0 < DP * E * (DA * Y) := by
    rcases Nat.eq_zero_or_pos (DP * E * (DA * Y)) with h0 | h
    · rw [h0] at pos; simp at pos
    · exact h
  exact rare_of_le (short_margins_fail_le odds cert hΔ hYE hk hlam hpos) num pos

/-- **Persistence after `k` slots, but for `2^-bits` of the draws**: the same for `persistence_but_rarely`. -/
theorem persistence_of (odds : SlotOdds hs os total PL PH DP PA DA) {Δ Y E L m0 : Nat} {v : Nat → Nat}
    (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) {k bits : Nat} (hk : 2 * Δ ≤ k + 2)
    (hlam : L * (PA * E + (DA - PA) * Y) ≤ DP * E * (DA * Y))
    (num : v 0 * (DP * E) ^ (2 * Δ - 1) * (L * (PA * E + (DA - PA) * Y)) ^ (k + 1) * (DP * E * (DA * Y)) ^ 2 *
        2 ^ bits ≤
      (L ^ (2 * Δ - 1) * m0) * (DP * E * (DA * Y) - L * (PA * E + (DA - PA) * Y)) ^ 2 *
        (DP * E * (DA * Y)) ^ (k + 1))
    (pos : 0 < (L ^ (2 * Δ - 1) * m0) * (DP * E * (DA * Y) - L * (PA * E + (DA - PA) * Y)) ^ 2 *
      (DP * E * (DA * Y)) ^ (k + 1)) (b N : Nat) :
    failures (draws hs.length os.length N)
        (fun ω => ∀ (p : Params) (mix : PanZk.Zkvm.SolanaSquared.Book.Dg → PanZk.Zkvm.SolanaSquared.Book.Dg →
            PanZk.Zkvm.SolanaSquared.Book.Dg) (now : Nat) (len : Nat → Nat) (s : SamasikaSummary)
          (hb fs : List Block) (h₁ h₂ : PanZk.Zkvm.SolanaSquared.Book.Dg), s.globalSlot < b → b + k ≤ now →
          now < N → Delivery Δ (won (producersOf hs os ω) total true) len → s.chainLength ≤ len s.globalSlot →
          len (now - Δ) ≤ (replay p mix s hb).chainLength → Ascending s.globalSlot fs →
          (∀ x, x ∈ fs → x.slot ≤ now ∧ won (producersOf hs os ω) total false x.slot = true) →
          shortRange p now ⟨replay p mix s fs, h₂⟩ ⟨replay p mix s hb, h₁⟩ = true →
          selectChain p now ⟨replay p mix s hb, h₁⟩ ⟨replay p mix s fs, h₂⟩ = ⟨replay p mix s hb, h₁⟩) *
        2 ^ bits ≤
      (draws hs.length os.length N).length := by
  have hpos : 0 < DP * E * (DA * Y) := by
    rcases Nat.eq_zero_or_pos (DP * E * (DA * Y)) with h0 | h
    · rw [h0] at pos; simp at pos
    · exact h
  exact rare_of_le (persistence_but_rarely odds cert hΔ hYE hk hlam hpos) num pos

/-- **A race over one window of `W` slots, but for `2^-bits` of the draws**: the slots won off the rules in it are
fewer than the isolated honest slots in it. -/
theorem race_of (odds : SlotOdds hs os total PL PH DP PA DA) {Δ Y E L m0 : Nat} {v : Nat → Nat}
    (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) {W bits : Nat}
    (num : v 0 * L ^ W * (PA * E + (DA - PA) * Y) ^ W * 2 ^ bits ≤ (DP * E) ^ W * (DA * Y) ^ W * m0)
    (pos : 0 < (DP * E) ^ W * (DA * Y) ^ W * m0) {a N : Nat} (hN : a + W ≤ N) :
    failures (draws hs.length os.length N)
        (fun ω => slotsIn (won (producersOf hs os ω) total false) a (a + W) <
          slotsIn (isolated Δ (won (producersOf hs os ω) total true)) a (a + W)) * 2 ^ bits ≤
      (draws hs.length os.length N).length :=
  rare_of_le (race_fails_le odds cert hΔ hYE hN hN) num pos

end Final

#assert_std_axioms Share.slotOdds final_of persistence_of race_of

end PanZk.Zkvm.Samasika
