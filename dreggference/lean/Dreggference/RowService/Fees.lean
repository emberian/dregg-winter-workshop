-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std

/-!
# Solana row service fees

The instruction distributes the entire system PDA balance. A bare transfer can
leave a balance for a later signer to distribute. The quote itself fixes two
rates and the proof fixes a withdrawal, but the splitter sees the balance at
execution. The results below concern arithmetic on a successful split. They
assume neither inclusion nor the identities of the accounts passed to CPI.
-/

namespace Dreggference.RowService.Fees

set_option autoImplicit false

structure Shares where
  capital : Nat
  upload : Nat
  closer : Nat
  deriving DecidableEq, Repr

/-- Division first, exactly as in dsig-solana-wire/src/row_service.rs. -/
def part (total bps : Nat) : Nat :=
  total / 10000 * bps + total % 10000 * bps / 10000

def split (t a b : Nat) : Shares :=
  ⟨part t a, part t b, t - part t a - part t b⟩

/-- Accepted rates are automatically in range for the two UInt16 inputs. -/
def feeShares (total capitalBps uploadBps : Nat) : Option Shares :=
  if total = 0 ∨ total ≥ 2^64 ∨ capitalBps + uploadBps ≥ 10000 then none
  else some (split total capitalBps uploadBps)

theorem part_eq (t a : Nat) : part t a = t * a / 10000 := by
  unfold part
  have h := congrArg (· * a) (Nat.div_add_mod t 10000)
  rw [Nat.add_mul, Nat.mul_assoc] at h
  rw [← h, Nat.mul_add_div (by decide : 10000 > 0)]

theorem accepted_iff {t a b : Nat} {s : Shares} :
    feeShares t a b = some s ↔
      0 < t ∧ t < 2^64 ∧ a + b < 10000 ∧ s = split t a b := by
  unfold feeShares
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  · simp only [Option.some.injEq]
    constructor
    · intro h
      exact ⟨by omega, by omega, by omega, h.symm⟩
    · exact fun h => h.2.2.2.symm

/-- Both named shares are rounded down. The closer always gets at least
one lamport, and neither of the two sequential subtractions underflows. -/
theorem named_lt {t a b : Nat} (ht : 0 < t) (h : a+b < 10000) :
    part t a + part t b < t := by
  rw [part_eq, part_eq]
  have h' := Nat.mul_lt_mul_of_pos_left h ht
  rw [Nat.mul_add] at h'
  omega

theorem conserves {t a b : Nat} {s : Shares} (h : feeShares t a b = some s) :
    s.capital + s.upload + s.closer = t ∧ 0 < s.closer := by
  obtain ⟨ht, _, hr, rfl⟩ := accepted_iff.mp h
  have := named_lt ht hr
  simp only [split]
  omega

/-- The fractional remainders accrue to the closing signer. -/
theorem rounding {t a b : Nat} (hr : a+b < 10000) :
    (split t a b).closer * 10000 =
      t * (10000 - (a+b)) + (t*a)%10000 + (t*b)%10000 := by
  simp only [split, part_eq]
  have h := Nat.mul_le_mul_left t (Nat.le_of_lt hr)
  rw [Nat.mul_add] at h
  rw [Nat.mul_sub, Nat.mul_add]
  omega

/-- At most one lamport can disappear from the closer's share when
additional funds arrive. The named payouts can only increase. -/
theorem dust_bound {t u a b : Nat} (hr : a+b < 10000) (htu : t ≤ u) :
    (split t a b).capital ≤ (split u a b).capital ∧
    (split t a b).upload ≤ (split u a b).upload ∧
    (split t a b).closer ≤ (split u a b).closer + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [split, part_eq]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right a htu)
  · simp only [split, part_eq]
    exact Nat.div_le_div_right (Nat.mul_le_mul_right b htu)
  · have h₁ := rounding (t:=t) hr
    have h₂ := rounding (t:=u) hr
    have := Nat.mul_le_mul_right (10000-(a+b)) htu
    omega

/-- At the demo rates, one extra lamport reduces the closer's share. -/
theorem dust_tight :
    feeShares 3499999 200 600 = some ⟨69999, 209999, 3220001⟩ ∧
    feeShares 3500000 200 600 = some ⟨70000, 210000, 3220000⟩ := by decide

/-- The two products and their sum each fit before u64 truncation. -/
theorem fits {t a : Nat} (ht : t < 2^64) (ha : a < 10000) :
    (t/10000)*a < 2^64 ∧ (t%10000)*a < 2^64 ∧ part t a < 2^64 := by
  have h := Nat.mul_le_mul_left t (Nat.le_of_lt ha)
  have j := Nat.mul_le_mul_left (t/10000) (Nat.le_of_lt ha)
  have k := Nat.mul_le_mul (Nat.le_of_lt (Nat.mod_lt t (by decide : 0 < 10000))) (Nat.le_of_lt ha)
  rw [part_eq]
  omega

def wordPart (t : UInt64) (a : UInt16) : UInt64 :=
  t / 10000 * a.toUInt64 + t % 10000 * a.toUInt64 / 10000

/-- Mirrored machine arithmetic. This includes the widened rate addition. -/
def wordSplit (t : UInt64) (a b : UInt16) : Option Shares :=
  if t = 0 ∨ a.toUInt32 + b.toUInt32 ≥ 10000 then none
  else
    let x := wordPart t a
    let y := wordPart t b
    some ⟨x.toNat, y.toNat, (t - x - y).toNat⟩

theorem wordPart_exact (t : UInt64) (a : UInt16) (ha : a.toNat < 10000) :
    (wordPart t a).toNat = part t.toNat a.toNat := by
  obtain ⟨h₁,h₂,h₃⟩ := fits t.toNat_lt ha
  simp only [wordPart, UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_mul,
             UInt64.toNat_mod, UInt16.toNat_toUInt64, show (10000 : UInt64).toNat = 10000 by decide]
  rw [Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]
  exact Nat.mod_eq_of_lt h₃

theorem wordSplit_exact (t : UInt64) (a b : UInt16) :
    wordSplit t a b = feeShares t.toNat a.toNat b.toNat := by
  have wide : a.toNat + b.toNat < 2^32 := by
    have := a.toNat_lt
    have := b.toNat_lt
    omega
  have guard : (t = 0 ∨ a.toUInt32 + b.toUInt32 ≥ 10000) ↔
      (t.toNat = 0 ∨ t.toNat ≥ 2^64 ∨ a.toNat + b.toNat ≥ 10000) := by
    rw [← UInt64.toNat_inj]
    simp only [GE.ge, UInt32.le_iff_toNat_le, UInt32.toNat_add, UInt16.toNat_toUInt32,
      Nat.mod_eq_of_lt wide, show (0 : UInt64).toNat = 0 by decide,
      show (10000 : UInt32).toNat = 10000 by decide]
    have := t.toNat_lt
    omega
  unfold wordSplit feeShares
  simp only [guard]
  split
  · rfl
  · have hx := wordPart_exact t a (by omega)
    have hy := wordPart_exact t b (by omega)
    have bound := named_lt (t:=t.toNat) (a:=a.toNat) (b:=b.toNat) (by omega) (by omega)
    have h₁ : wordPart t a ≤ t := UInt64.le_iff_toNat_le.mpr (by omega)
    have h₂ : wordPart t b ≤ t - wordPart t a := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h₁]
      omega
    rw [UInt64.toNat_sub_of_le _ _ h₂, UInt64.toNat_sub_of_le _ _ h₁, hx, hy]
    rfl

/-! ## Quoting against an unknown pot balance

For a named payee we require its exact floor share to cover cost. For the
closer we require coverage even if all rounding advantages disappear.
This yields a monotone sufficient criterion. Its least quote can exceed
the least quote that works at one exact balance. A rate of zero cannot
fund a positive cost. The out-of-range value 2^64 signals infeasibility.
-/

def Covers (paid cost : Shares) : Prop :=
  cost.capital ≤ paid.capital ∧ cost.upload ≤ paid.upload ∧ cost.closer ≤ paid.closer

private def namedFloor (n rate : Nat) : Nat :=
  if n = 0 then 0 else if rate = 0 then 2^64 else (n*10000 - 1)/rate + 1

private def closerFloor (n rate : Nat) : Nat :=
  if n = 0 then 0 else (n-1)*10000/rate + 1

def sufficient (a b : Nat) (cost : Shares) : Nat :=
  if a+b ≥ 10000 then 2^64 else
    max (max 1 (namedFloor cost.capital a))
      (max (namedFloor cost.upload b) (closerFloor cost.closer (10000-(a+b))))

private theorem namedFloor_iff {t : Nat} (ht : t < 2^64) (n r : Nat) :
    namedFloor n r ≤ t ↔ n*10000 ≤ t*r := by
  unfold namedFloor
  split
  · subst n
    simp
  · split
    · subst r
      rw [Nat.mul_zero]
      omega
    · rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by omega : 0 < r)]
      omega

private theorem closerFloor_iff {r : Nat} (hr : 0 < r) (n t : Nat) :
    closerFloor n r ≤ t ↔ n*10000 ≤ t*r + 9999 := by
  unfold closerFloor
  split
  · subst n
    simp
  · rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hr]
    omega

/-- Necessary and sufficient for the *conservative* quote rule. The
closer's lower bound is ceil(t*(10000-a-b)/10000) by conservation. -/
theorem sufficient_iff {t a b : Nat} (ht : t < 2^64) (cost : Shares) :
    sufficient a b cost ≤ t ↔
      0 < t ∧ a+b < 10000 ∧ cost.capital*10000 ≤ t*a ∧ cost.upload*10000 ≤ t*b ∧
        cost.closer*10000 ≤ t*(10000-(a+b)) + 9999 := by
  unfold sufficient
  split
  · omega
  · rw [Nat.max_le, Nat.max_le, Nat.max_le, namedFloor_iff ht, namedFloor_iff ht,
        closerFloor_iff (by omega : 0 < 10000 - (a+b))]
    omega

/-- Cover all three budgets at the quoted price or any larger balance
fitting UInt64. This is about the split of a single distribution, not an
assurance that a particular participant gets to sign or collect. -/
theorem sufficient_covers {t a b : Nat} {cost : Shares}
    (ht : t < 2^64) (hq : sufficient a b cost ≤ t) :
    ∃ s, feeShares t a b = some s ∧ Covers s cost := by
  obtain ⟨hp,hr,hc,hu,hk⟩ := (sufficient_iff ht cost).mp hq
  refine ⟨split t a b, accepted_iff.mpr ⟨hp,ht,hr,rfl⟩, ?_, ?_, ?_⟩
  · simp only [split, part_eq]
    omega
  · simp only [split, part_eq]
    omega
  · have := rounding (t:=t) hr
    omega

/-- The illustrative price pays all direct costs in this measured run.
Inputs are setup, upload signatures and the remaining signatures plus
durable state. They exclude retries, opportunity cost and operator margin. -/
theorem fixture :
    sufficient 200 600 ⟨5000, 105000, 3071080⟩ = 3338130 ∧
    feeShares 3500000 200 600 = some ⟨70000, 210000, 3220000⟩ := by decide

/-- The distribution at a *specific* total covers all three costs. -/
def Funded (a b : Nat) (cost : Shares) (t : Nat) : Prop :=
  0 < t ∧ t < 2^64 ∧ a+b < 10000 ∧ Covers (split t a b) cost

instance (a b : Nat) (cost : Shares) (t : Nat) : Decidable (Funded a b cost t) := by
  unfold Funded Covers
  infer_instance

theorem funded_iff {a b : Nat} {cost : Shares} {t : Nat} :
    Funded a b cost t ↔ ∃ s, feeShares t a b = some s ∧ Covers s cost := by
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨_, accepted_iff.mpr ⟨h₁,h₂,h₃,rfl⟩, h₄⟩
  · rintro ⟨_,h,h₄⟩
    obtain ⟨h₁,h₂,h₃,rfl⟩ := accepted_iff.mp h
    exact ⟨h₁,h₂,h₃,h₄⟩

/-- The combined named remainders are at most 19,998. The smallest
positive residual rate earns at least one scaled unit per extra lamport,
so 9,999 additional lamports always suffice to bridge the gap. -/
theorem search_window {a b : Nat} {cost : Shares} {t : Nat} (h : Funded a b cost t) :
    min (sufficient a b cost) (2^64) ≤ t + 9999 := by
  by_cases large : 2^64 ≤ t+9999
  · exact Nat.le_trans (Nat.min_le_right ..) large
  obtain ⟨hp,_,hr,hc,hu,hk⟩ := h
  simp only [split, part_eq] at hc hu
  apply Nat.le_trans (Nat.min_le_left ..)
  apply (sufficient_iff (by omega) cost).mpr
  have r := rounding (t:=t) hr
  have gap := Nat.le_mul_of_pos_right 9999 (by omega : 0 < 10000-(a+b))
  simp only [Nat.add_mul]
  omega

private def lower (a b : Nat) (cost : Shares) : Nat → Nat → Nat
  | 0, t => t
  | n+1, t => if Funded a b cost (t-1) then lower a b cost n (t-1) else t

private theorem lower_spec {a b n u : Nat} {cost : Shares}
    (above : ∀ t, u ≤ t → t < 2^64 → Funded a b cost t)
    (below : ∀ t, Funded a b cost t → u ≤ t+n) (cap : u ≤ 2^64) :
    lower a b cost n u ≤ 2^64 ∧
    ∀ q, lower a b cost n u ≤ q ↔ ∀ t, q ≤ t → t < 2^64 → Funded a b cost t := by
  induction n generalizing u with
  | zero =>
    refine ⟨cap, fun q => ⟨fun h t ht => above t (Nat.le_trans h ht), ?_⟩⟩
    intro h
    by_cases bound : q < 2^64
    · exact below q (h q (Nat.le_refl _) bound)
    · exact Nat.le_trans cap (Nat.le_of_not_gt bound)
  | succ n ih =>
    rw [lower]
    split
    · rename_i h
      apply ih (u:=u-1)
      · intro t ht lt
        by_cases e : t = u-1
        · exact e.symm ▸ h
        · exact above t (by omega) lt
      · intro t ht
        have := below t ht
        omega
      · omega
    · rename_i h
      refine ⟨cap, fun q => ⟨fun l t ht => above t (Nat.le_trans l ht), ?_⟩⟩
      intro all
      by_cases small : q < u
      · exact (h (all (u-1) (by omega) (by omega))).elim
      · omega

/-- Scan back from the conservative threshold to the last failing total.
This searches at most 9,999 prices regardless of the token amount. The
sentinel 2^64 means that no representable robust quote exists. -/
def minimum (a b : Nat) (cost : Shares) : Nat :=
  lower a b cost 9999 (min (sufficient a b cost) (2^64))

theorem minimum_spec (a b : Nat) (cost : Shares) (q : Nat) :
    minimum a b cost ≤ q ↔
      ∀ t, q ≤ t → t < 2^64 → ∃ s, feeShares t a b = some s ∧ Covers s cost := by
  have h := lower_spec (a:=a) (b:=b) (cost:=cost) (n:=9999)
    (u:=min (sufficient a b cost) (2^64))
    (fun t ht cap => funded_iff.mpr (sufficient_covers cap (by omega)))
    (fun _ => search_window) (Nat.min_le_right ..)
  simp only [← funded_iff]
  exact h.2 q

theorem minimum_le (a b : Nat) (cost : Shares) : minimum a b cost ≤ 2^64 :=
  (minimum_spec a b cost _).mpr fun t h h' => by omega

theorem infeasible_iff (a b : Nat) (cost : Shares) :
    minimum a b cost = 2^64 ↔
    ¬ ∃ q, q < 2^64 ∧
      ∀ t, q ≤ t → t < 2^64 → ∃ s, feeShares t a b = some s ∧ Covers s cost := by
  simp only [← minimum_spec]
  have bound := minimum_le a b cost
  constructor
  · rintro h ⟨q, hq, hmin⟩
    omega
  · intro h
    by_cases smaller : minimum a b cost < 2^64
    · exact (h ⟨_, smaller, Nat.le_refl _⟩).elim
    · omega

/-- Here the conservative rule exceeds the exact robust minimum by one. -/
theorem fixture_minimum :
    minimum 200 600 ⟨5000,105000,3071080⟩ = 3338129 := by decide


/-- Two bare withdrawals may land before anyone calls split_fee. With the
same rates, each named payee gets either the sum of the two individual
floors or one extra lamport. The closing signer can lose two versus the
sum of two individual closer awards. -/
theorem merge {x y a b : Nat} (hx : 0 < x) (hy : 0 < y)
    (hr : a+b < 10000) (hw : x+y < 2^64) :
    feeShares (x+y) a b = some (split (x+y) a b) ∧
    (split (x+y) a b).closer ≤ (split x a b).closer + (split y a b).closer ∧
    (split x a b).closer + (split y a b).closer ≤ (split (x+y) a b).closer + 2 := by
  refine ⟨accepted_iff.mpr ⟨by omega,hw,hr,rfl⟩, ?_⟩
  have carry (r : Nat) :
      part x r + part y r ≤ part (x+y) r ∧ part (x+y) r ≤ part x r + part y r + 1 := by
    simp only [part_eq, Nat.add_mul]
    omega
  have h₁ := carry a
  have h₂ := carry b
  have h₃ := named_lt hx hr
  have h₄ := named_lt hy hr
  have h₅ := named_lt (by omega : 0 < x+y) hr
  simp only [split]
  omega

theorem merge_tight :
    feeShares 3499999 200 600 = some ⟨69999,209999,3220001⟩ ∧
    feeShares (3499999 + 3499999) 200 600 = some ⟨139999,419999,6440000⟩ := by decide

/-- The SDK accepts an interval of quotes that covers all three cost caps
even if the operator raises its price, up to the wallet's net floor. The
proof still binds a single exact price. -/
def exitRange (a b : Nat) (cost : Shares) (gross floor : Nat) : Option (Nat × Nat) :=
  let lo := minimum a b cost
  if lo + max 1 floor ≤ gross then some (lo, gross - max 1 floor) else none

theorem exit_range_iff {a b gross floor fee : Nat} {cost : Shares} :
    (∃ lo hi, exitRange a b cost gross floor = some (lo, hi) ∧ lo ≤ fee ∧ fee ≤ hi) ↔
    (∀ t, fee ≤ t → t < 2^64 → Funded a b cost t) ∧
    fee < gross ∧ floor ≤ gross - fee := by
  have hm : minimum a b cost ≤ fee ↔ ∀ t, fee ≤ t → t < 2^64 → Funded a b cost t := by
    simpa only [← funded_iff] using minimum_spec a b cost fee
  rw [← hm]
  unfold exitRange
  dsimp only
  split
  · simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨lo, hi, ⟨rfl, rfl⟩, _, _⟩
      omega
    · intro h
      exact ⟨_, _, ⟨rfl,rfl⟩, h.1, by omega⟩
  · constructor
    · rintro ⟨_, _, he, _⟩
      contradiction
    · intro h
      exfalso
      omega

theorem exit_conserves {a b gross floor fee : Nat} {cost : Shares}
    (hg : gross < 2^64)
    (h : ∃ lo hi, exitRange a b cost gross floor = some (lo, hi) ∧ lo ≤ fee ∧ fee ≤ hi) :
    ∃ s, feeShares fee a b = some s ∧ Covers s cost ∧
      0 < gross - fee ∧ floor ≤ gross - fee ∧
      gross - fee + s.capital + s.upload + s.closer = gross := by
  obtain ⟨hf, _, _⟩ := exit_range_iff.mp h
  obtain ⟨s, hs, hc⟩ := funded_iff.mp (hf fee (Nat.le_refl _) (by omega))
  have := (conserves hs).1
  exact ⟨s, hs, hc, by omega, by omega, by omega⟩
end Dreggference.RowService.Fees
