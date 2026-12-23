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
* `final_of`, `race_of`, `floor_of`: from a bound of `MarginOdds` and one comparison of numbers to
  `failures · 2^bits ≤ draws`.
* `final_*`, `floor_*`, `mean_margin_*`: the numbers, for honest fractions of 2/3, 3/5 and 11/20.
-/

namespace PanZk.Zkvm.Samasika

open PanZk.Zkvm.SolanaSquared.Book (Dg)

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

/-- On all but `2^-bits` of the draws, whatever the slot `b` and the horizon: every `ShortRangeMargin` with the fork
point before `b` and the reader `k` slots after `b` or later holds. A block of slot `b` is then on the chain of every
reader that `short_range_persistence` speaks of, for good. -/
def FinalAfter (hs os : List Nat) (total Δ k bits : Nat) : Prop :=
  ∀ b N, failures (draws hs.length os.length N)
      (fun ω => ∀ t₀ now, t₀ < b → b + k ≤ now → now < N →
        ShortRangeMargin (producersOf hs os ω) total Δ t₀ now) * 2 ^ bits ≤
    (draws hs.length os.length N).length

/-- On all but `2^-bits` of the draws, whatever the slot `b` and the horizon: `short_range_persistence` for every
fork that leaves before `b` and every reader `k` slots after `b` or later, with no margin assumed. -/
def PersistsAfter (hs os : List Nat) (total Δ k bits : Nat) : Prop :=
  ∀ b N, failures (draws hs.length os.length N)
      (fun ω => ∀ (p : Params) (mix : Dg → Dg → Dg) (now : Nat) (len : Nat → Nat) (s : SamasikaSummary)
        (hb fs : List Block) (h₁ h₂ : Dg), s.globalSlot < b → b + k ≤ now → now < N →
        Delivery Δ (won (producersOf hs os ω) total true) len → s.chainLength ≤ len s.globalSlot →
        len (now - Δ) ≤ (replay p mix s hb).chainLength → Ascending s.globalSlot fs →
        (∀ x, x ∈ fs → x.slot ≤ now ∧ won (producersOf hs os ω) total false x.slot = true) →
        shortRange p now ⟨replay p mix s fs, h₂⟩ ⟨replay p mix s hb, h₁⟩ = true →
        selectChain p now ⟨replay p mix s hb, h₁⟩ ⟨replay p mix s fs, h₂⟩ = ⟨replay p mix s hb, h₁⟩) * 2 ^ bits ≤
    (draws hs.length os.length N).length

/-- **Final after `k` slots, but for `2^-bits` of the draws.** One comparison of numbers turns
`short_margins_fail_le` and `persistence_but_rarely` into `FinalAfter` and `PersistsAfter`. -/
theorem final_of (odds : SlotOdds hs os total PL PH DP PA DA) {Δ Y E L m0 : Nat} {v : Nat → Nat}
    (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) (hL : 0 < L) (hm0 : 0 < m0)
    (hlam : L * (PA * E + (DA - PA) * Y) < DP * E * (DA * Y)) {k bits : Nat} (hk : 2 * Δ ≤ k + 2)
    (num : v 0 * (DP * E) ^ (2 * Δ - 1) * (L * (PA * E + (DA - PA) * Y)) ^ (k + 1) * (DP * E * (DA * Y)) ^ 2 *
        2 ^ bits ≤
      (L ^ (2 * Δ - 1) * m0) * (DP * E * (DA * Y) - L * (PA * E + (DA - PA) * Y)) ^ 2 *
        (DP * E * (DA * Y)) ^ (k + 1)) :
    FinalAfter hs os total Δ k bits ∧ PersistsAfter hs os total Δ k bits := by
  have hpos : 0 < DP * E * (DA * Y) := Nat.lt_of_le_of_lt (Nat.zero_le _) hlam
  have pos : 0 < (L ^ (2 * Δ - 1) * m0) * (DP * E * (DA * Y) - L * (PA * E + (DA - PA) * Y)) ^ 2 *
      (DP * E * (DA * Y)) ^ (k + 1) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hL) hm0) (Nat.pow_pos (Nat.sub_pos_of_lt hlam)))
      (Nat.pow_pos hpos)
  exact ⟨fun b N => rare_of_le (short_margins_fail_le odds cert hΔ hYE hk (Nat.le_of_lt hlam) hpos) num pos,
    fun b N => rare_of_le (persistence_but_rarely odds cert hΔ hYE hk (Nat.le_of_lt hlam) hpos) num pos⟩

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

/-- On all but `windows · 2^-bits` of the draws, whatever the last sub-window `S` and the horizon: every
`LongRangeMargin` with the reader up to `S` holds for the floor; `windows = S + 1 - windowLen - graceSubWindows`. -/
def FloorHolds (p : Params) (hs os : List Nat) (total Δ floor bits : Nat) : Prop :=
  ∀ S N, S * p.subWindowSlots ≤ N → failures (draws hs.length os.length N)
      (fun ω => ∀ fork now, p.subWindow now ≤ S → p.graceSubWindows ≤ p.subWindow fork + 1 →
        p.subWindow fork + 1 + windowLen ≤ p.subWindow now →
        LongRangeMargin p (producersOf hs os ω) total Δ fork now floor) * 2 ^ bits ≤
    (S + 1 - windowLen - p.graceSubWindows) * (draws hs.length os.length N).length

/-- On all but `windows · 2^-bits` of the draws: `margin_beats_long_range_fork` for every fork and every reader up to
`S`, with no margin assumed. -/
def LongRangeRuleHolds (p : Params) (hs os : List Nat) (total Δ bits : Nat) : Prop :=
  ∀ S N, S * p.subWindowSlots ≤ N → failures (draws hs.length os.length N)
      (fun ω => ∀ (mix : Dg → Dg → Dg) (seed stakes hash : Dg) (fork now : Nat) (hb fs : List Block)
        (h₁ h₂ : Dg), p.subWindow now ≤ S → p.graceSubWindows ≤ p.subWindow fork + 1 →
        p.subWindow fork + 1 + windowLen ≤ p.subWindow now →
        Ascending 0 hb → (replay p mix (genesis p seed stakes hash) hb).globalSlot ≤ now →
        (∀ t, t < p.subWindow now * p.subWindowSlots →
          isolated Δ (won (producersOf hs os ω) total true) t = true → t ∈ 0 :: hb.map Block.slot) →
        Ascending 0 fs → (replay p mix (genesis p seed stakes hash) fs).globalSlot ≤ now →
        (∀ x, x ∈ fs → fork < x.slot → won (producersOf hs os ω) total false x.slot = true) →
        shortRange p now ⟨replay p mix (genesis p seed stakes hash) hb, h₁⟩
          ⟨replay p mix (genesis p seed stakes hash) fs, h₂⟩ = false →
        betterChain p now ⟨replay p mix (genesis p seed stakes hash) hb, h₁⟩
          ⟨replay p mix (genesis p seed stakes hash) fs, h₂⟩ = true) * 2 ^ bits ≤
    (S + 1 - windowLen - p.graceSubWindows) * (draws hs.length os.length N).length

theorem rare_of_le_times {F A B Om c k : Nat} (h : F * A ≤ k * (B * Om)) (hc : B * c ≤ A) (hA : 0 < A) :
    F * c ≤ k * Om := by
  apply Nat.le_of_mul_le_mul_right _ hA
  calc F * c * A = F * A * c := by ac_rfl
    _ ≤ k * (B * Om) * c := Nat.mul_le_mul_right _ h
    _ = k * Om * (B * c) := by ac_rfl
    _ ≤ k * Om * A := Nat.mul_le_mul_left _ hc

/-- **The floor in every window, but for `2^-bits` a window.** One comparison of numbers turns
`long_margins_fail_le` and `long_range_rule_but_rarely` into `FloorHolds` and `LongRangeRuleHolds`. -/
theorem floor_of (p : Params) (odds : SlotOdds hs os total PL PH DP PA DA) {Δ Y E L m0 : Nat} {v : Nat → Nat}
    (cert : Cert Δ Y E PL PH DP L m0 v) (hΔ : 0 < Δ) (hYE : Y ≤ E) {Ya Ea : Nat} (hYEa : Ya ≤ Ea)
    {floor bits : Nat} (hfl : 0 < floor) (hfW : floor ≤ p.fullDensity)
    (num : ((PA * Ea + (DA - PA) * Ya) ^ p.fullDensity *
          (Y ^ (floor - 1) * E ^ (p.fullDensity - (floor - 1)) * DP ^ p.fullDensity * m0) +
        v 0 * L ^ p.fullDensity * (Ea ^ floor * Ya ^ (p.fullDensity - floor) * DA ^ p.fullDensity)) * 2 ^ bits ≤
      Ea ^ floor * Ya ^ (p.fullDensity - floor) * DA ^ p.fullDensity *
        (Y ^ (floor - 1) * E ^ (p.fullDensity - (floor - 1)) * DP ^ p.fullDensity * m0))
    (pos : 0 < Ea ^ floor * Ya ^ (p.fullDensity - floor) * DA ^ p.fullDensity *
      (Y ^ (floor - 1) * E ^ (p.fullDensity - (floor - 1)) * DP ^ p.fullDensity * m0)) :
    FloorHolds p hs os total Δ floor bits ∧ LongRangeRuleHolds p hs os total Δ bits :=
  ⟨fun _ _ hN => rare_of_le_times (long_margins_fail_le p odds cert hΔ hYE hYEa hfl hfW hN) num pos,
    fun _ _ hN => rare_of_le_times (long_range_rule_but_rarely p odds cert hΔ hYE hYEa hfl hfW hN) num pos⟩

end Final

/-! ## The numbers

For the threshold table of `VrfThreshold` and stake tables in which the honest keys, at most `2^20` of them, hold the
stated fraction of a total of at least `2^32 - 1` (`Share`). A delay of `Δ` slots is `Delivery Δ`: the winner of a slot
has seen every honest block up to `Δ` slots before it. `E = 2^24` throughout; each `Y`, vector and `L` is what
`findCert` returned.

The comparisons are of whole numbers and are checked by the kernel. Each count of slots was found by bisection
(`finalAfter`) as the least for which its comparison holds; what is stated is that it is enough. A sharper bound would
give fewer: the two unions of `short_margins_fail_le` cost the factor `1 / (1 - λ)^2`, about a third of the slots at
2/3 and a delay of 4. -/

/-- The honest keys of a table: at most this many. -/
abbrev maxKeys : Nat := 2 ^ 20

theorem maxKeys_ok : oddsPH ≤ oddsDP maxKeys := by decide +kernel

/-- There are such tables: one honest key and one key off the rules, for each of the three fractions. -/
theorem shares_exist :
    Share [2 * 2 ^ 32] [2 ^ 32] (3 * 2 ^ 32) 2 3 maxKeys ∧ Share [3 * 2 ^ 32] [2 * 2 ^ 32] (5 * 2 ^ 32) 3 5 maxKeys ∧
      Share [11 * 2 ^ 32] [9 * 2 ^ 32] (20 * 2 ^ 32) 11 20 maxKeys := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> decide

def vec_two_thirds_delay1 (c : Nat) : Nat := [1099511627777].getD c 1

theorem cert_two_thirds_delay1 : Cert 1 11840414 (2 ^ 24) (oddsPL 2 3 maxKeys) oddsPH (oddsDP maxKeys)
    307961369109994833485242922 1099511627777 vec_two_thirds_delay1 := by decide +kernel

/-- **Honest keys with 2/3 of the stake, a delay of 1.** A block is final at `2^-40` after 28,397, `2^-80` after 47,684, `2^-128` after 70,829 slots. -/
theorem final_two_thirds_delay1 {hs os : List Nat} {total : Nat} (sh : Share hs os total 2 3 maxKeys) :
    (FinalAfter hs os total 1 28397 40 ∧ PersistsAfter hs os total 1 28397 40) ∧
      (FinalAfter hs os total 1 47684 80 ∧ PersistsAfter hs os total 1 47684 80) ∧
      (FinalAfter hs os total 1 70829 128 ∧ PersistsAfter hs os total 1 70829 128) := by
  have odds := sh.slotOdds (by decide) (by decide) maxKeys_ok
  exact ⟨final_of odds cert_two_thirds_delay1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 28397) (bits := 40) (by decide) (by decide +kernel),
    final_of odds cert_two_thirds_delay1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 47684) (bits := 80) (by decide) (by decide +kernel),
    final_of odds cert_two_thirds_delay1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 70829) (bits := 128) (by decide) (by decide +kernel)⟩

def vec_two_thirds_delay4 (c : Nat) : Nat := [1099511627777, 1094315803924, 1089011307070, 1083595864270].getD c 1

theorem cert_two_thirds_delay4 : Cert 4 11981027 (2 ^ 24) (oddsPL 2 3 maxKeys) oddsPH (oddsDP maxKeys)
    308059077777764590928132685 1083595864270 vec_two_thirds_delay4 := by decide +kernel

/-- **Honest keys with 2/3 of the stake, a delay of 4.** A block is final at `2^-40` after 32,652, `2^-80` after 54,664, `2^-128` after 81,078 slots. -/
theorem final_two_thirds_delay4 {hs os : List Nat} {total : Nat} (sh : Share hs os total 2 3 maxKeys) :
    (FinalAfter hs os total 4 32652 40 ∧ PersistsAfter hs os total 4 32652 40) ∧
      (FinalAfter hs os total 4 54664 80 ∧ PersistsAfter hs os total 4 54664 80) ∧
      (FinalAfter hs os total 4 81078 128 ∧ PersistsAfter hs os total 4 81078 128) := by
  have odds := sh.slotOdds (by decide) (by decide) maxKeys_ok
  exact ⟨final_of odds cert_two_thirds_delay4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 32652) (bits := 40) (by decide) (by decide +kernel),
    final_of odds cert_two_thirds_delay4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 54664) (bits := 80) (by decide) (by decide +kernel),
    final_of odds cert_two_thirds_delay4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 81078) (bits := 128) (by decide) (by decide +kernel)⟩

def vec_two_thirds_delay8 (c : Nat) : Nat := [1099511627777, 1094833600143, 1090055526413, 1085175266962, 1080190636407, 1075099402627, 1069899285765, 1064587957206].getD c 1

theorem cert_two_thirds_delay8 : Cert 8 12216670 (2 ^ 24) (oddsPL 2 3 maxKeys) oddsPH (oddsDP maxKeys)
    308201180789645127175837472 1064587957206 vec_two_thirds_delay8 := by decide +kernel

/-- **Honest keys with 2/3 of the stake, a delay of 8.** A block is final at `2^-40` after 40,587, `2^-80` after 67,646, `2^-128` after 100,117 slots. -/
theorem final_two_thirds_delay8 {hs os : List Nat} {total : Nat} (sh : Share hs os total 2 3 maxKeys) :
    (FinalAfter hs os total 8 40587 40 ∧ PersistsAfter hs os total 8 40587 40) ∧
      (FinalAfter hs os total 8 67646 80 ∧ PersistsAfter hs os total 8 67646 80) ∧
      (FinalAfter hs os total 8 100117 128 ∧ PersistsAfter hs os total 8 100117 128) := by
  have odds := sh.slotOdds (by decide) (by decide) maxKeys_ok
  exact ⟨final_of odds cert_two_thirds_delay8 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 40587) (bits := 40) (by decide) (by decide +kernel),
    final_of odds cert_two_thirds_delay8 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 67646) (bits := 80) (by decide) (by decide +kernel),
    final_of odds cert_two_thirds_delay8 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 100117) (bits := 128) (by decide) (by decide +kernel)⟩

def vec_three_fifths_delay1 (c : Nat) : Nat := [1099511627777].getD c 1

theorem cert_three_fifths_delay1 : Cert 1 13683979 (2 ^ 24) (oddsPL 3 5 maxKeys) oddsPH (oddsDP maxKeys)
    308625124725643798767759179 1099511627777 vec_three_fifths_delay1 := by decide +kernel

/-- **Honest keys with 3/5 of the stake, a delay of 1.** A block is final at `2^-40` after 84,581, `2^-80` after 139,242, `2^-128` after 204,835 slots. -/
theorem final_three_fifths_delay1 {hs os : List Nat} {total : Nat} (sh : Share hs os total 3 5 maxKeys) :
    (FinalAfter hs os total 1 84581 40 ∧ PersistsAfter hs os total 1 84581 40) ∧
      (FinalAfter hs os total 1 139242 80 ∧ PersistsAfter hs os total 1 139242 80) ∧
      (FinalAfter hs os total 1 204835 128 ∧ PersistsAfter hs os total 1 204835 128) := by
  have odds := sh.slotOdds (by decide) (by decide) maxKeys_ok
  exact ⟨final_of odds cert_three_fifths_delay1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 84581) (bits := 40) (by decide) (by decide +kernel),
    final_of odds cert_three_fifths_delay1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 139242) (bits := 80) (by decide) (by decide +kernel),
    final_of odds cert_three_fifths_delay1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 204835) (bits := 128) (by decide) (by decide +kernel)⟩

def vec_three_fifths_delay4 (c : Nat) : Nat := [1099511627777, 1096710904957, 1093845502852, 1090913927773].getD c 1

theorem cert_three_fifths_delay4 : Cert 4 13902696 (2 ^ 24) (oddsPL 3 5 maxKeys) oddsPH (oddsDP maxKeys)
    308716384760222189112209494 1090913927773 vec_three_fifths_delay4 := by decide +kernel

/-- **Honest keys with 3/5 of the stake, a delay of 4.** A block is final at `2^-40` after 106,959, `2^-80` after 175,333, `2^-128` after 257,383 slots. -/
theorem final_three_fifths_delay4 {hs os : List Nat} {total : Nat} (sh : Share hs os total 3 5 maxKeys) :
    (FinalAfter hs os total 4 106959 40 ∧ PersistsAfter hs os total 4 106959 40) ∧
      (FinalAfter hs os total 4 175333 80 ∧ PersistsAfter hs os total 4 175333 80) ∧
      (FinalAfter hs os total 4 257383 128 ∧ PersistsAfter hs os total 4 257383 128) := by
  have odds := sh.slotOdds (by decide) (by decide) maxKeys_ok
  exact ⟨final_of odds cert_three_fifths_delay4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 106959) (bits := 40) (by decide) (by decide +kernel),
    final_of odds cert_three_fifths_delay4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 175333) (bits := 80) (by decide) (by decide +kernel),
    final_of odds cert_three_fifths_delay4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 257383) (bits := 128) (by decide) (by decide +kernel)⟩

def vec_three_fifths_delay8 (c : Nat) : Nat := [1099511627777, 1097188777689, 1094811274642, 1092377832739, 1089887135827, 1087337836787, 1084728556805, 1082057884625].getD c 1

theorem cert_three_fifths_delay8 : Cert 8 14254114 (2 ^ 24) (oddsPL 3 5 maxKeys) oddsPH (oddsDP maxKeys)
    308847531245931064263688366 1082057884625 vec_three_fifths_delay8 := by decide +kernel

/-- **Honest keys with 3/5 of the stake, a delay of 8.** A block is final at `2^-40` after 157,638, `2^-80` after 256,668, `2^-128` after 375,504 slots. -/
theorem final_three_fifths_delay8 {hs os : List Nat} {total : Nat} (sh : Share hs os total 3 5 maxKeys) :
    (FinalAfter hs os total 8 157638 40 ∧ PersistsAfter hs os total 8 157638 40) ∧
      (FinalAfter hs os total 8 256668 80 ∧ PersistsAfter hs os total 8 256668 80) ∧
      (FinalAfter hs os total 8 375504 128 ∧ PersistsAfter hs os total 8 375504 128) := by
  have odds := sh.slotOdds (by decide) (by decide) maxKeys_ok
  exact ⟨final_of odds cert_three_fifths_delay8 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 157638) (bits := 40) (by decide) (by decide +kernel),
    final_of odds cert_three_fifths_delay8 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 256668) (bits := 80) (by decide) (by decide +kernel),
    final_of odds cert_three_fifths_delay8 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 375504) (bits := 128) (by decide) (by decide +kernel)⟩

def vec_eleven_twentieths_delay1 (c : Nat) : Nat := [1099511627777].getD c 1

theorem cert_eleven_twentieths_delay1 : Cert 1 15169331 (2 ^ 24) (oddsPL 11 20 maxKeys) oddsPH (oddsDP maxKeys)
    309075040086549607421738126 1099511627777 vec_eleven_twentieths_delay1 := by decide +kernel

/-- **Honest keys with 11/20 of the stake, a delay of 1.** A block is final at `2^-40` after 364,021, `2^-80` after 584,902 slots. -/
theorem final_eleven_twentieths_delay1 {hs os : List Nat} {total : Nat} (sh : Share hs os total 11 20 maxKeys) :
    (FinalAfter hs os total 1 364021 40 ∧ PersistsAfter hs os total 1 364021 40) ∧
      (FinalAfter hs os total 1 584902 80 ∧ PersistsAfter hs os total 1 584902 80) := by
  have odds := sh.slotOdds (by decide) (by decide) maxKeys_ok
  exact ⟨final_of odds cert_eleven_twentieths_delay1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 364021) (bits := 40) (by decide) (by decide +kernel),
    final_of odds cert_eleven_twentieths_delay1 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 584902) (bits := 80) (by decide) (by decide +kernel)⟩

def vec_eleven_twentieths_delay4 (c : Nat) : Nat := [1099511627777, 1098326846147, 1097112962165, 1095869260976].getD c 1

theorem cert_eleven_twentieths_delay4 : Cert 4 15450640 (2 ^ 24) (oddsPL 11 20 maxKeys) oddsPH (oddsDP maxKeys)
    309159860593555547695025995 1095869260976 vec_eleven_twentieths_delay4 := by decide +kernel

/-- **Honest keys with 11/20 of the stake, a delay of 4.** A block is final at `2^-40` after 590,256, `2^-80` after 941,227, `2^-128` after 1,362,393 slots. -/
theorem final_eleven_twentieths_delay4 {hs os : List Nat} {total : Nat} (sh : Share hs os total 11 20 maxKeys) :
    (FinalAfter hs os total 4 590256 40 ∧ PersistsAfter hs os total 4 590256 40) ∧
      (FinalAfter hs os total 4 941227 80 ∧ PersistsAfter hs os total 4 941227 80) ∧
      (FinalAfter hs os total 4 1362393 128 ∧ PersistsAfter hs os total 4 1362393 128) := by
  have odds := sh.slotOdds (by decide) (by decide) maxKeys_ok
  exact ⟨final_of odds cert_eleven_twentieths_delay4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 590256) (bits := 40) (by decide) (by decide +kernel),
    final_of odds cert_eleven_twentieths_delay4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 941227) (bits := 80) (by decide) (by decide +kernel),
    final_of odds cert_eleven_twentieths_delay4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
      (k := 1362393) (bits := 128) (by decide) (by decide +kernel)⟩

/-! ### The floor of the long-range rule, at `ssqParams`

The windows of `ssqParams` are `ssqParams.fullDensity` slots. For each stake fraction, a floor between the slots won off
the rules in a window and the isolated honest slots in one, and the chance that some window misses it: `2^-bits` for
each measured window up to the reader's. -/

def floorVec_two_thirds_delay4 (c : Nat) : Nat := [1099511627777, 1094746450404, 1089879740816, 1084909335652].getD c 1

theorem floorCert_two_thirds_delay4 : Cert 4 12373402 (2 ^ 24) (oddsPL 2 3 maxKeys) oddsPH (oddsDP maxKeys)
    308177263580655258288971156 1084909335652 floorVec_two_thirds_delay4 := by decide +kernel

/-- **Honest keys with 2/3 of the stake, a delay of 4, the windows of `ssqParams`.** Each measured window has
fewer than 1929 slots won off the rules and at least 1929 isolated honest slots, but for `2^-143` a window. -/
theorem floor_two_thirds_delay4 {hs os : List Nat} {total : Nat} (sh : Share hs os total 2 3 maxKeys) :
    FloorHolds ssqParams hs os total 4 1929 143 ∧ LongRangeRuleHolds ssqParams hs os total 4 143 :=
  floor_of ssqParams (sh.slotOdds (by decide) (by decide) maxKeys_ok) floorCert_two_thirds_delay4 (by decide) (by decide)
    (Ya := 11928668) (Ea := 2 ^ 24) (by decide) (floor := 1929) (bits := 143) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def floorVec_three_fifths_delay4 (c : Nat) : Nat := [1099511627777, 1097029654287, 1094489643114, 1091890237123].getD c 1

theorem floorCert_three_fifths_delay4 : Cert 4 14227635 (2 ^ 24) (oddsPL 3 5 maxKeys) oddsPH (oddsDP maxKeys)
    308803861721433937910296956 1091890237123 floorVec_three_fifths_delay4 := by decide +kernel

/-- **Honest keys with 3/5 of the stake, a delay of 4, the windows of `ssqParams`.** Each measured window has
fewer than 2004 slots won off the rules and at least 2004 isolated honest slots, but for `2^-44` a window. -/
theorem floor_three_fifths_delay4 {hs os : List Nat} {total : Nat} (sh : Share hs os total 3 5 maxKeys) :
    FloorHolds ssqParams hs os total 4 2004 44 ∧ LongRangeRuleHolds ssqParams hs os total 4 44 :=
  floor_of ssqParams (sh.slotOdds (by decide) (by decide) maxKeys_ok) floorCert_three_fifths_delay4 (by decide) (by decide)
    (Ya := 13783880) (Ea := 2 ^ 24) (by decide) (floor := 2004) (bits := 44) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def floorVec_eleven_twentieths_delay4 (c : Nat) : Nat := [1099511627777, 1098408405473, 1097278002364, 1096119748778].getD c 1

theorem floorCert_eleven_twentieths_delay4 : Cert 4 15541686 (2 ^ 24) (oddsPL 11 20 maxKeys) oddsPH (oddsDP maxKeys)
    309182243580459204440696925 1096119748778 floorVec_eleven_twentieths_delay4 := by decide +kernel

/-- **Honest keys with 11/20 of the stake, a delay of 4, the windows of `ssqParams`.** Each measured window has
fewer than 2014 slots won off the rules and at least 2014 isolated honest slots, but for `2^-8` a window: a bound that
says something for fewer than 256 windows. -/
theorem floor_eleven_twentieths_delay4 {hs os : List Nat} {total : Nat} (sh : Share hs os total 11 20 maxKeys) :
    FloorHolds ssqParams hs os total 4 2014 8 ∧ LongRangeRuleHolds ssqParams hs os total 4 8 :=
  floor_of ssqParams (sh.slotOdds (by decide) (by decide) maxKeys_ok) floorCert_eleven_twentieths_delay4 (by decide) (by decide)
    (Ya := 15446066) (Ea := 2 ^ 24) (by decide) (floor := 2014) (bits := 8) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-! ### The delay a stake fraction tolerates

A margin needs isolated honest slots to be more frequent than slots won off the rules. At the ends of the odds that
`Share.odds` gives (one honest key with the fraction and one key off the rules with the rest come as close as rounding
allows), the chance `p (1 - p)^(Δ - 1)` of an isolated honest slot is above the chance of a slot won off the rules at
every delay up to a limit and below it at every delay past it. This compares two mean rates; it is not a bound on the
chance that a margin fails past the limit. Near the limit the bounds are useless: the slots to finality grow without
end. -/

/-- The chance of an isolated honest slot at delay `Δ`, at the low end of the honest odds, is above the chance of a
slot won off the rules. -/
def MeanMargin (num den Δ : Nat) : Prop :=
  oddsPA num den * oddsDP maxKeys ^ Δ <
    oddsPL num den maxKeys * (oddsDP maxKeys - oddsPL num den maxKeys) ^ (Δ - 1) * 2 ^ 64

instance (num den Δ : Nat) : Decidable (MeanMargin num den Δ) := by unfold MeanMargin; infer_instance

/-- A shorter delay keeps the margin. -/
theorem MeanMargin.mono {num den Δ Δ' : Nat} (h : MeanMargin num den Δ) (h1 : 1 ≤ Δ') (h2 : Δ' ≤ Δ) :
    MeanMargin num den Δ' := by
  unfold MeanMargin at h ⊢
  obtain ⟨e, rfl⟩ : ∃ e, Δ = Δ' + e := ⟨Δ - Δ', by omega⟩
  rw [show Δ' + e - 1 = Δ' - 1 + e by omega, Nat.pow_add, Nat.pow_add] at h
  have hM : (oddsDP maxKeys - oddsPL num den maxKeys) ^ e ≤ oddsDP maxKeys ^ e :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) e
  generalize oddsPA num den = PA at *
  generalize oddsDP maxKeys = DP at *
  generalize oddsPL num den maxKeys = PL at *
  generalize (2 : Nat) ^ 64 = W at *
  generalize (DP - PL) ^ e = Me at *
  generalize (DP - PL) ^ (Δ' - 1) = M1 at *
  refine Nat.lt_of_not_le fun hle => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h ?_)
  calc PL * (M1 * Me) * W = PL * M1 * W * Me := by ac_rfl
    _ ≤ PA * DP ^ Δ' * Me := Nat.mul_le_mul_right _ hle
    _ ≤ PA * DP ^ Δ' * DP ^ e := Nat.mul_le_mul_left _ hM
    _ = PA * (DP ^ Δ' * DP ^ e) := Nat.mul_assoc _ _ _

/-- At 2/3: a margin in the mean at every delay up to 41 slots, and at none from 42. -/
theorem mean_margin_two_thirds :
    (∀ Δ, 1 ≤ Δ → Δ ≤ 41 → MeanMargin 2 3 Δ) ∧ ∀ Δ, 42 ≤ Δ → ¬ MeanMargin 2 3 Δ :=
  ⟨fun _ h1 h2 => MeanMargin.mono (by decide +kernel) h1 h2,
    fun _ h1 h => absurd (h.mono (by decide) h1) (by decide +kernel)⟩

/-- At 3/5: up to 27 slots, and at none from 28. -/
theorem mean_margin_three_fifths :
    (∀ Δ, 1 ≤ Δ → Δ ≤ 27 → MeanMargin 3 5 Δ) ∧ ∀ Δ, 28 ≤ Δ → ¬ MeanMargin 3 5 Δ :=
  ⟨fun _ h1 h2 => MeanMargin.mono (by decide +kernel) h1 h2,
    fun _ h1 h => absurd (h.mono (by decide) h1) (by decide +kernel)⟩

/-- At 11/20: up to 15 slots, and at none from 16. -/
theorem mean_margin_eleven_twentieths :
    (∀ Δ, 1 ≤ Δ → Δ ≤ 15 → MeanMargin 11 20 Δ) ∧ ∀ Δ, 16 ≤ Δ → ¬ MeanMargin 11 20 Δ :=
  ⟨fun _ h1 h2 => MeanMargin.mono (by decide +kernel) h1 h2,
    fun _ h1 h => absurd (h.mono (by decide) h1) (by decide +kernel)⟩

#assert_std_axioms Share.slotOdds final_of race_of floor_of shares_exist
  cert_two_thirds_delay1 final_two_thirds_delay1 cert_two_thirds_delay4 final_two_thirds_delay4
  cert_two_thirds_delay8 final_two_thirds_delay8 cert_three_fifths_delay1 final_three_fifths_delay1
  cert_three_fifths_delay4 final_three_fifths_delay4 cert_three_fifths_delay8 final_three_fifths_delay8
  cert_eleven_twentieths_delay1 final_eleven_twentieths_delay1 cert_eleven_twentieths_delay4 final_eleven_twentieths_delay4
  floorCert_two_thirds_delay4 floor_two_thirds_delay4 floorCert_three_fifths_delay4 floor_three_fifths_delay4
  floorCert_eleven_twentieths_delay4 floor_eleven_twentieths_delay4 mean_margin_two_thirds mean_margin_three_fifths
  mean_margin_eleven_twentieths

end PanZk.Zkvm.Samasika
