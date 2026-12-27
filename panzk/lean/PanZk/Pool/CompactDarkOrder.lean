-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Pool.FlowKeeperSettle
import PanZk.Pool.FlowOrderAdmission
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# CompactDarkOrder: Threshold-Sealed Limit Orders Over `Pool5Spend` & `ClosingBook`

Replaces `88.2 KB` Hint-MLWE flow ciphertexts + `320 KB` `FLAD` admission proofs with a
compact `~1.6–2.0 KB` threshold/TIBE-sealed order witness + verifiable `GF(q₁)` Shamir shares
anchored directly to a single `Pool5Spend` (`DRGPOOL5`, `1` `Transparent320` hiding receiver room)
escrow note commitment `intentCommitment`.

## Security & Accounting Model

1. **Collision-Resistant Escrow & Capability Binding (`intentCommitment`, `escrowNote_inj`)**:
   - `OrderTerms` binds the market `(venue, money, goods)`, side, `limitTick < 128`, `lots`,
     `collateralPerLot`, `escrowAmount`, `feeCm`, view-only keeper mint capability
     `(moneyOwner, goodsOwner, saltOut, escrowOwner, saltIn)` (zero spend key!), and `blinding`
     into a 1-block-per-node `TurboSHAKE256` commitment `intentCommitment m o`, carried in the
     `DRGPOOL5` escrow note's `appTag`.
   - `intentCommitment_inj` and `escrowNote_inj` reduce any distinct opening of the same escrow
     commitment to an explicit `TraceCollision` of two named `TurboSHAKE256` blocks.

2. **Threshold Privacy Over `GF(q₁)` (`compact_dark_shamir_t_minus_1_privacy`)**:
   - The clearing triple `(sell, limitTick, lots)` packs injectively into a single `39`-bit
     scalar `< q₁ = 2^61 - 139263` (`packOrderQ1`, `unpackOrderQ1_packOrderQ1`).
   - For any general `(t, N)` committee (`d = t - 1`) and any coalition of `m ≤ t - 1` corrupt
     seats, `FlowCurve.shiftShamirRand` induces a constructive two-sided bijection (`Type`, zero
     `Classical.choice`) swapping any two candidate orders while leaving all coalition shares
     identically unchanged.

3. **Uniform-Price Clearing, Limit Improvement & Deterministic Refund Fallback**:
   - Active orders clear at uniform `Clear` (`tick`, `price`, `size`, `kBuy`, `kSell`) with
     limit improvement (`compact_dark_fill_respects_limit`): buyers only fill when
     `c.tick ≤ o.limitTick` (`c.price ≤ ladderPrice o.limitTick`) and sellers only fill when
     `o.limitTick ≤ c.tick` (`ladderPrice o.limitTick ≤ c.price`), with `0 ≤ fill ≤ lots * 256`.
   - Malformed shares or failed FO re-encryptions deterministically fall back to `0`-fill full
     principal refund (`RefundFallback`, `compact_dark_malformed_refund_fallback`): the full
     `escrowAmount` returns in its exact original asset (`0` principal loss even for underfunded
     malformed orders), while charging at most the bounded public `spoilerFee` out of the
     separate `feeDeposit` (`feeCharged + feeRefund = feeDeposit`).
   - Every order — filled, partial, unfilled, or malformed-refunded — emits two uniform
     `DRGPOOL5` output commitments `(outMoney, outGoods)` (`compact_dark_uniform_two_note_shape`).

4. **Batch Value Conservation, Duplicate-Escrow Exclusion & 100%-Corrupt-Committee Non-Custodial Safety**:
   - `BatchConservation` enforces `uniqueEscrows : (entries.map (·.escrowCm)).Nodup` so a corrupt
     committee cannot duplicate even a `0`-fill malformed entry to double-mint refund notes from
     one spent escrow. (The outer `ClosingBook` / `Pool5Spend` layer pins `(market, ladder,
     spoilerFee, border)` and matches `entries.map (·.escrowCm)` and `feeDeposit` one-to-one
     against the locked batch's spent escrow/fee notes.)
   - `compact_dark_batch_conserves_value`: across every accepted batch (`BatchConservation`),
     money, goods, and fee escrows balance to the exact atom alongside the AMM/ladder border `d`.
   - `compact_dark_no_theft_under_dishonest_committee`: **even if 100% of the committee is
     corrupt**, for any `LadderPriced` clearing `c` and accepted `ClosingBook` batch containing
     an honest trader's escrow note `o.escrowNote m`, either two named `TurboSHAKE256` blocks
     collide, or the output commitments `(cmM, cmG)` are the exact `DRGPOOL5` notes payable to
     `o.moneyOwner` and `o.goodsOwner` with `o.saltOut` satisfying either a full principal refund
     or a limit-respecting fill at `c` with zero principal stolen AND zero batch inflation!
     (Classification note: falsely labeling an active order `.malformed` steals `0` principal
     because 100% of `escrowAmount` is refunded; preventing arbitrary `spoilerFee` griefing out
     of `feeDeposit` relies on `> 2/3`-honest classification or an in-circuit FO+Shamir proof.)
-/

namespace PanZk.Pool.CompactDarkOrder

open PanZk.Pool.PoolSpend (hash32Lo SpongeQuery TraceCollision TraceCollision.pair TraceCollision.mono)
open PanZk.Pool.Pool5Spend (note5Tag note5Words note5Commit pool5_distinct_note_openings_collision)
open PanZk.Pool.SwapClear (Word none4)
open PanZk.Pool.FlowCurve (q1 FlowStepSchedule sumSchedules shamirShareMod shiftShamirRand
  shamir_collusion_view_hiding_bijection)
open PanZk.Pool.FlowKeeperSettle (Market Clear Border grains maskOf maskOf_inj Opened
  Opened.commit Opened.query Opened.commit_inj Slot Slot.Shaped boughtOf soldOf)
open PanZk.Pool.FlowOrderAdmission (Ladder)

set_option autoImplicit false

/-! ## 1. Domain Tags & `OrderTerms` Commitment Structure -/

/-- `"DRGCDOMK/v1"` (`11` B). -/
def marketTagBytes : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x44, 0x4F, 0x4D, 0x4B, 0x2F, 0x76, 0x31]
/-- `"DRGCDOPO/v1"` (`11` B). -/
def payoutTagBytes : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x44, 0x4F, 0x50, 0x4F, 0x2F, 0x76, 0x31]
/-- `"DRGCDOCAP/v1"` (`12` B). -/
def capTagBytes : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x44, 0x4F, 0x43, 0x41, 0x50, 0x2F, 0x76, 0x31]
/-- `"DRGCDOTM/v1"` (`11` B). -/
def termsCoreTagBytes : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x44, 0x4F, 0x54, 0x4D, 0x2F, 0x76, 0x31]
/-- `"DRGCDOIN/v1"` (`11` B). -/
def intentTagBytes : List UInt8 :=
  [0x44, 0x52, 0x47, 0x43, 0x44, 0x4F, 0x49, 0x4E, 0x2F, 0x76, 0x31]

/-- Maximum lots per compact dark order (`2^30`, matching `FLOW_ADMIT_MAX_LOTS`). -/
def maxOrderLots : Nat := 2 ^ 30

/-- Complete terms committed by a `CompactDarkOrder`'s `Pool5Spend` escrow note.
Contains NO spend key — only the view-only keeper mint capability `(moneyOwner, goodsOwner, saltOut,
escrowOwner, saltIn)` and the limit-order trading parameters. -/
structure OrderTerms where
  sell : Bool
  limitTick : Word
  lots : Word
  collateralPerLot : Word
  escrowAmount : Word
  feeCm : List Word
  moneyOwner : List Word
  goodsOwner : List Word
  saltOut : List Word
  escrowOwner : List Word
  saltIn : List Word
  blinding : List Word
  deriving DecidableEq

/-- Word-length well-formedness of `OrderTerms`. -/
structure OrderTerms.Shaped (o : OrderTerms) : Prop where
  feeCm : o.feeCm.length = 4
  moneyOwner : o.moneyOwner.length = 4
  goodsOwner : o.goodsOwner.length = 4
  saltOut : o.saltOut.length = 3
  escrowOwner : o.escrowOwner.length = 4
  saltIn : o.saltIn.length = 3
  blinding : o.blinding.length = 4

def checkOrderShaped (o : OrderTerms) : Bool :=
  (o.feeCm.length == 4) && (o.moneyOwner.length == 4) && (o.goodsOwner.length == 4) &&
  (o.saltOut.length == 3) && (o.escrowOwner.length == 4) && (o.saltIn.length == 3) &&
  (o.blinding.length == 4)

theorem OrderTerms.shaped_of_check {o : OrderTerms} (h : checkOrderShaped o = true) : o.Shaped := by
  unfold checkOrderShaped at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

def checkMarketShaped (m : Market) : Bool :=
  (m.venue.length == 4) && (m.money.length == 4) && (m.goods.length == 4) &&
  (m.money != m.goods)

theorem marketShaped_of_check {m : Market} (h : checkMarketShaped m = true) : m.Shaped := by
  unfold checkMarketShaped at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- 1-block digest of the market `(venue, money, goods)` (`11 + 12*8 = 107 ≤ 135` B). -/
def marketDigest (m : Market) : List Word :=
  hash32Lo marketTagBytes (m.venue ++ m.money ++ m.goods)

/-- 1-block digest of the payout recipient capability (`11 + 11*8 = 99 ≤ 135` B). -/
def OrderTerms.payoutCap (o : OrderTerms) : List Word :=
  hash32Lo payoutTagBytes (o.moneyOwner ++ o.goodsOwner ++ o.saltOut)

/-- 1-block digest of the view-only keeper mint capability (`12 + 11*8 = 100 ≤ 135` B). -/
def OrderTerms.capabilitiesDigest (o : OrderTerms) : List Word :=
  hash32Lo capTagBytes (o.payoutCap ++ o.escrowOwner ++ o.saltIn)

/-- Core terms payload (`13` words = `104` B + `11` B tag = `115 ≤ 135` B). -/
def OrderTerms.termsCoreWords (o : OrderTerms) : List Word :=
  [maskOf o.sell, o.limitTick, o.lots, o.collateralPerLot, o.escrowAmount] ++
    o.feeCm ++ o.capabilitiesDigest

/-- 1-block digest of core trading terms + fee commitment + capabilities digest. -/
def OrderTerms.termsCore (o : OrderTerms) : List Word :=
  hash32Lo termsCoreTagBytes o.termsCoreWords

/-- **Public `intentCommitment`** bound inside the `Pool5Spend` escrow note's `appTag`:
`H("DRGCDOIN/v1", marketDigest m ++ termsCore o ++ o.blinding)` (`11 + 12*8 = 107 ≤ 135` B). -/
def intentCommitment (m : Market) (o : OrderTerms) : List Word :=
  hash32Lo intentTagBytes (marketDigest m ++ o.termsCore ++ o.blinding)

/-- The `DRGPOOL5` escrow note created by the trader's `Pool5Spend` (`1` `Transparent320` room). -/
def OrderTerms.escrowNote (m : Market) (o : OrderTerms) : List Word :=
  note5Commit (m.pick o.sell) o.escrowAmount o.escrowOwner (intentCommitment m o) o.saltIn

/-- The two uniform `DRGPOOL5` output notes minted on settlement or refund (`appTag = 0`). -/
def OrderTerms.moneyNote (m : Market) (o : OrderTerms) (amt : Word) : List Word :=
  note5Commit m.money amt o.moneyOwner none4 o.saltOut

def OrderTerms.goodsNote (m : Market) (o : OrderTerms) (amt : Word) : List Word :=
  note5Commit m.goods amt o.goodsOwner none4 o.saltOut

/-- All 1-block `TurboSHAKE256` sponge queries defining `intentCommitment m o`. -/
def OrderTerms.intentQueries (m : Market) (o : OrderTerms) : List SpongeQuery :=
  [ (payoutTagBytes, o.moneyOwner ++ o.goodsOwner ++ o.saltOut)
  , (capTagBytes, o.payoutCap ++ o.escrowOwner ++ o.saltIn)
  , (termsCoreTagBytes, o.termsCoreWords)
  , (intentTagBytes, marketDigest m ++ o.termsCore ++ o.blinding) ]

/-- All 1-block `TurboSHAKE256` sponge queries defining `escrowNote m o`. -/
def OrderTerms.escrowQueries (m : Market) (o : OrderTerms) : List SpongeQuery :=
  (note5Tag, note5Words (m.pick o.sell) o.escrowAmount o.escrowOwner (intentCommitment m o) o.saltIn) ::
    o.intentQueries m

private theorem hash32Lo_length (tag : List UInt8) (xs : List Word) :
    (hash32Lo tag xs).length = 4 := by
  simp [hash32Lo]

/-- **Collision-resistant intent binding**: two distinct shaped `OrderTerms` under the same
market with the same `intentCommitment` exhibit an explicit `TraceCollision` between two of their
named 1-block `TurboSHAKE256` sponge queries. -/
theorem intentCommitment_inj {m : Market} {a b : OrderTerms}
    (ha : a.Shaped) (hb : b.Shaped) (heq : intentCommitment m a = intentCommitment m b) :
    a = b ∨ TraceCollision (a.intentQueries m ++ b.intentQueries m) := by
  have hmLen : (marketDigest m).length = 4 := hash32Lo_length _ _
  have htcA : a.termsCore.length = 4 := hash32Lo_length _ _
  have htcB : b.termsCore.length = 4 := hash32Lo_length _ _
  have hcapA : a.capabilitiesDigest.length = 4 := hash32Lo_length _ _
  have hcapB : b.capabilitiesDigest.length = 4 := hash32Lo_length _ _
  have hpoA : a.payoutCap.length = 4 := hash32Lo_length _ _
  have hpoB : b.payoutCap.length = 4 := hash32Lo_length _ _
  by_cases hIntIn : marketDigest m ++ a.termsCore ++ a.blinding =
      marketDigest m ++ b.termsCore ++ b.blinding
  · have h1 := hIntIn
    simp only [List.append_assoc] at h1
    have hRest := (List.append_inj h1 rfl).2
    obtain ⟨hCoreEq, hBlind⟩ := List.append_inj hRest (htcA.trans htcB.symm)
    by_cases hCoreIn : a.termsCoreWords = b.termsCoreWords
    · unfold OrderTerms.termsCoreWords at hCoreIn
      have h2 := hCoreIn
      simp only [List.append_assoc] at h2
      obtain ⟨hFive, hFeeCap⟩ := List.append_inj h2 rfl
      obtain ⟨hFeeEq, hCapEq⟩ := List.append_inj hFeeCap (ha.feeCm.trans hb.feeCm.symm)
      simp only [List.cons.injEq, and_true] at hFive
      obtain ⟨hSellM, hTickEq, hLotsEq, hColEq, hEscEq⟩ := hFive
      have hSellEq : a.sell = b.sell := maskOf_inj hSellM
      by_cases hCapIn : a.payoutCap ++ a.escrowOwner ++ a.saltIn =
          b.payoutCap ++ b.escrowOwner ++ b.saltIn
      · have h3 := hCapIn
        simp only [List.append_assoc] at h3
        obtain ⟨hPoEq, hEscSalt⟩ := List.append_inj h3 (hpoA.trans hpoB.symm)
        obtain ⟨hEscOwnEq, hSaltInEq⟩ :=
          List.append_inj hEscSalt (ha.escrowOwner.trans hb.escrowOwner.symm)
        by_cases hPoIn : a.moneyOwner ++ a.goodsOwner ++ a.saltOut =
            b.moneyOwner ++ b.goodsOwner ++ b.saltOut
        · have h4 := hPoIn
          simp only [List.append_assoc] at h4
          obtain ⟨hMonOwnEq, hGdsSalt⟩ :=
            List.append_inj h4 (ha.moneyOwner.trans hb.moneyOwner.symm)
          obtain ⟨hGdsOwnEq, hSaltOutEq⟩ :=
            List.append_inj hGdsSalt (ha.goodsOwner.trans hb.goodsOwner.symm)
          left
          cases a; cases b
          simp only [OrderTerms.mk.injEq]
          exact ⟨hSellEq, hTickEq, hLotsEq, hColEq, hEscEq, hFeeEq,
                 hMonOwnEq, hGdsOwnEq, hSaltOutEq, hEscOwnEq, hSaltInEq, hBlind⟩
        · have lA : payoutTagBytes.length + 8 * (a.moneyOwner ++ a.goodsOwner ++ a.saltOut).length ≤ 135 := by
            simp [payoutTagBytes, ha.moneyOwner, ha.goodsOwner, ha.saltOut]
          have lB : payoutTagBytes.length + 8 * (b.moneyOwner ++ b.goodsOwner ++ b.saltOut).length ≤ 135 := by
            simp [payoutTagBytes, hb.moneyOwner, hb.goodsOwner, hb.saltOut]
          refine .inr ((TraceCollision.pair lA lB hPoIn hPoEq).mono fun q hq => ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> simp [OrderTerms.intentQueries]
      · have lA : capTagBytes.length + 8 * (a.payoutCap ++ a.escrowOwner ++ a.saltIn).length ≤ 135 := by
          simp [capTagBytes, hpoA, ha.escrowOwner, ha.saltIn]
        have lB : capTagBytes.length + 8 * (b.payoutCap ++ b.escrowOwner ++ b.saltIn).length ≤ 135 := by
          simp [capTagBytes, hpoB, hb.escrowOwner, hb.saltIn]
        refine .inr ((TraceCollision.pair lA lB hCapIn hCapEq).mono fun q hq => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp [OrderTerms.intentQueries]
    · have lA : termsCoreTagBytes.length + 8 * a.termsCoreWords.length ≤ 135 := by
        simp [termsCoreTagBytes, OrderTerms.termsCoreWords, ha.feeCm, hcapA]
      have lB : termsCoreTagBytes.length + 8 * b.termsCoreWords.length ≤ 135 := by
        simp [termsCoreTagBytes, OrderTerms.termsCoreWords, hb.feeCm, hcapB]
      refine .inr ((TraceCollision.pair lA lB hCoreIn hCoreEq).mono fun q hq => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp [OrderTerms.intentQueries]
  · have lA : intentTagBytes.length + 8 * (marketDigest m ++ a.termsCore ++ a.blinding).length ≤ 135 := by
      simp [intentTagBytes, hmLen, htcA, ha.blinding]
    have lB : intentTagBytes.length + 8 * (marketDigest m ++ b.termsCore ++ b.blinding).length ≤ 135 := by
      simp [intentTagBytes, hmLen, htcB, hb.blinding]
    refine .inr ((TraceCollision.pair lA lB hIntIn heq).mono fun q hq => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [OrderTerms.intentQueries]

/-- **One `DRGPOOL5` escrow commitment, one `OrderTerms`**: any distinct opening produces an
explicit `TraceCollision` of two `TurboSHAKE256` blocks. -/
theorem escrowNote_inj {m : Market} (hm : m.Shaped) {a b : OrderTerms}
    (ha : a.Shaped) (hb : b.Shaped) (heq : a.escrowNote m = b.escrowNote m) :
    a = b ∨ TraceCollision (a.escrowQueries m ++ b.escrowQueries m) := by
  have pl : ∀ s, (m.pick s).length = 4 := fun s => by
    cases s <;> simp [Market.pick, hm.money, hm.goods]
  have hICa : (intentCommitment m a).length = 4 := hash32Lo_length _ _
  have hICb : (intentCommitment m b).length = 4 := hash32Lo_length _ _
  by_cases hSame : ((m.pick a.sell, a.escrowAmount, a.escrowOwner, intentCommitment m a, a.saltIn) :
      List Word × Word × List Word × List Word × List Word) =
      (m.pick b.sell, b.escrowAmount, b.escrowOwner, intentCommitment m b, b.saltIn)
  · simp only [Prod.mk.injEq] at hSame
    obtain ⟨_, _, _, hIntEq, _⟩ := hSame
    rcases intentCommitment_inj ha hb hIntEq with rfl | hc
    · exact .inl rfl
    · refine .inr (hc.mono fun q hq => ?_)
      simp only [OrderTerms.escrowQueries, List.mem_append, List.mem_cons] at hq ⊢
      rcases hq with hq | hq
      · exact .inl (.inr hq)
      · exact .inr (.inr hq)
  · refine .inr ((pool5_distinct_note_openings_collision _ _ _ _ _ _ _ _ _ _
      (pl _) ha.escrowOwner hICa ha.saltIn (pl _) hb.escrowOwner hICb hb.saltIn heq hSame).mono
      fun q hq => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp [OrderTerms.escrowQueries]

/-! ## 2. `GF(q₁)` Order Packing & General `(t, N)` Shamir Threshold Privacy -/

/-- Pack `(sell, limitTick, lots)` into a single 39-bit scalar `< q₁ = 2^61 - 139263`. -/
def packOrderQ1 (sell : Bool) (limitTick lots : Nat) : Nat :=
  lots * 256 + (if sell then 128 else 0) + limitTick

/-- Unpack `(sell, limitTick, lots)` from a `GF(q₁)` scalar. -/
def unpackOrderQ1 (x : Nat) : Bool × Nat × Nat :=
  (decide (128 ≤ x % 256), x % 128, x / 256)

theorem packOrderQ1_lt_q1 {sell : Bool} {limitTick lots : Nat}
    (ht : limitTick < 128) (hl : lots ≤ maxOrderLots) :
    packOrderQ1 sell limitTick lots < q1 := by
  unfold maxOrderLots at hl
  unfold packOrderQ1 q1
  cases sell <;> simp <;> omega

theorem unpackOrderQ1_packOrderQ1 (sell : Bool) {limitTick : Nat} (ht : limitTick < 128)
    (lots : Nat) :
    unpackOrderQ1 (packOrderQ1 sell limitTick lots) = (sell, limitTick, lots) := by
  unfold unpackOrderQ1 packOrderQ1
  cases sell with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    have hmod256 : (lots * 256 + limitTick) % 256 = limitTick := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hmod128 : (lots * 256 + limitTick) % 128 = limitTick := by
      have hrew : lots * 256 + limitTick = 128 * (2 * lots) + limitTick := by omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have hdiv256 : (lots * 256 + limitTick) / 256 = lots := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hmod256, hmod128, hdiv256]
    simp [show ¬ (128 ≤ limitTick) by omega]
  | true =>
    simp only [↓reduceIte]
    have hmod256 : (lots * 256 + 128 + limitTick) % 256 = 128 + limitTick := by
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hmod128 : (lots * 256 + 128 + limitTick) % 128 = limitTick := by
      have hrew : lots * 256 + 128 + limitTick = 128 * (2 * lots + 1) + limitTick := by omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have hdiv256 : (lots * 256 + 128 + limitTick) / 256 = lots := by
      rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hmod256, hmod128, hdiv256]
    simp [show 128 ≤ 128 + limitTick by omega]

theorem q1_gt_one : 1 < q1 := by decide

/-- **General `(t, N)` Shamir Threshold Privacy over `GF(q₁)` (`d = t - 1`)**:
For any threshold `t ≥ 1` (`d = t - 1`) and any corrupt coalition of `m ≤ t - 1` seats with
non-zero evaluation points `alphas` and mod-`q₁` inverses `invs`, there is a constructive
two-sided bijection on dealer Shamir randomness swapping ANY two candidate compact orders
`(s₀, l₀, q₀) ↔ (s₁, l₁, q₁)` while leaving every corrupt seat's share bit-for-bit identical! -/
theorem compact_dark_shamir_t_minus_1_privacy
    (t : Nat) (_ht : 1 ≤ t) (alphas invs : List Nat)
    (hlen_eq : alphas.length = invs.length)
    (hcorrupt_lt : invs.length < t)
    (hinv_pairs : ∀ p ∈ alphas.zip invs, (p.2 * p.1) % q1 = 1)
    (sell0 sell1 : Bool) (tick0 tick1 lots0 lots1 : Nat) :
    let d := t - 1
    let p0 := packOrderQ1 sell0 tick0 lots0
    let p1 := packOrderQ1 sell1 tick1 lots1
    let fwd := shiftShamirRand q1 q1_gt_one (d := d) invs p0 p1
    let bwd := shiftShamirRand q1 q1_gt_one (d := d) invs p1 p0
    Function.LeftInverse bwd fwd ∧
    Function.RightInverse bwd fwd ∧
    (∀ (rand : Fin d → Fin q1) (alpha : Nat), alpha ∈ alphas →
      shamirShareMod q1 d p1 (fwd rand) alpha =
        shamirShareMod q1 d p0 rand alpha) :=
  shamir_collusion_view_hiding_bijection q1_gt_one (t - 1) alphas invs hlen_eq (by omega)
    hinv_pairs (packOrderQ1 sell0 tick0 lots0) (packOrderQ1 sell1 tick1 lots1)

/-! ## 3. Uniform-Price Clearing, Limit Improvement & Deterministic Refund Fallback -/

/-- Price of one grain at `tick` on `l : Ladder`. -/
def ladderPrice (l : Ladder) (tick : Nat) : Nat :=
  l.base.toNat + l.step.toNat * tick

/-- Worst-case unit cost per grain at the order's limit tick. -/
def OrderTerms.unitAtLimit (l : Ladder) (o : OrderTerms) : Nat :=
  if o.sell then l.size.toNat else ladderPrice l o.limitTick.toNat

/-- Funding & range invariant for an active order on `l : Ladder`.
Matches Rust `OrderWitness::check` (`1 ≤ lots ≤ min(l.most, maxOrderLots)`). -/
structure OrderTerms.WellFunded (l : Ladder) (o : OrderTerms) : Prop where
  tickLt : o.limitTick.toNat < 128
  lotsPos : 0 < o.lots.toNat
  lotsLe : o.lots.toNat ≤ l.most.toNat
  lotsMax : o.lots.toNat ≤ maxOrderLots
  collateralCovers : grains * o.unitAtLimit l ≤ o.collateralPerLot.toNat
  escrowCovers : o.lots.toNat * o.collateralPerLot.toNat ≤ o.escrowAmount.toNat

def checkOrderWellFunded (l : Ladder) (o : OrderTerms) : Bool :=
  decide (o.limitTick.toNat < 128) &&
  decide (0 < o.lots.toNat) &&
  decide (o.lots.toNat ≤ l.most.toNat) &&
  decide (o.lots.toNat ≤ maxOrderLots) &&
  decide (grains * o.unitAtLimit l ≤ o.collateralPerLot.toNat) &&
  decide (o.lots.toNat * o.collateralPerLot.toNat ≤ o.escrowAmount.toNat)

theorem OrderTerms.wellFunded_of_check {l : Ladder} {o : OrderTerms}
    (h : checkOrderWellFunded l o = true) : o.WellFunded l := by
  unfold checkOrderWellFunded at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Clearing price & ration bounds consistent with `l : Ladder` (strictly positive price and
size, matching Rust `FlowClear::well_formed` and rejecting degenerate zero-price ladders). -/
structure LadderPriced (l : Ladder) (c : Clear) : Prop where
  tickLt : c.tick.toNat < 128
  pricePos : 0 < c.price.toNat
  sizePos : 0 < c.size.toNat
  priceEq : c.price.toNat = ladderPrice l c.tick.toNat
  sizeEq : c.size = l.size
  kBuyLe : c.kBuy.toNat ≤ grains
  kSellLe : c.kSell.toNat ≤ grains

def checkLadderPriced (l : Ladder) (c : Clear) : Bool :=
  decide (c.tick.toNat < 128) &&
  decide (0 < c.price.toNat) &&
  decide (0 < c.size.toNat) &&
  decide (c.price.toNat = ladderPrice l c.tick.toNat) &&
  (c.size == l.size) &&
  decide (c.kBuy.toNat ≤ grains) &&
  decide (c.kSell.toNat ≤ grains)

theorem ladderPriced_of_check {l : Ladder} {c : Clear}
    (h : checkLadderPriced l c = true) : LadderPriced l c := by
  unfold checkLadderPriced at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Deterministic post-lock share verification verdict for a submitted `CompactDarkOrder`. -/
inductive OrderStatus where
  | active
  | malformed
  deriving DecidableEq, Repr

/-- Grains per lot assigned to an order under clearing `c` and status `st`.
Malformed shares ALWAYS receive `0` grains (deterministic refund fallback). -/
def OrderTerms.grainShare (c : Clear) (st : OrderStatus) (o : OrderTerms) : Nat :=
  match st with
  | .malformed => 0
  | .active =>
    if o.sell then
      if o.limitTick.toNat < c.tick.toNat then grains
      else if o.limitTick.toNat = c.tick.toNat then c.kSell.toNat
      else 0
    else
      if c.tick.toNat < o.limitTick.toNat then grains
      else if c.tick.toNat = o.limitTick.toNat then c.kBuy.toNat
      else 0

def OrderTerms.fillGrains (c : Clear) (st : OrderStatus) (o : OrderTerms) : Nat :=
  o.lots.toNat * o.grainShare c st

def OrderTerms.spent (c : Clear) (st : OrderStatus) (o : OrderTerms) : Nat :=
  o.fillGrains c st * (if o.sell then c.size.toNat else c.price.toNat)

def OrderTerms.got (c : Clear) (st : OrderStatus) (o : OrderTerms) : Nat :=
  o.fillGrains c st * (if o.sell then c.price.toNat else c.size.toNat)

/-- Deterministic `(money, goods)` amounts minted into the two uniform `DRGPOOL5` output notes. -/
def OrderTerms.mintNotes (c : Clear) (st : OrderStatus) (o : OrderTerms) : Nat × Nat :=
  if o.sell then
    (o.got c st, o.escrowAmount.toNat - o.spent c st)
  else
    (o.escrowAmount.toNat - o.spent c st, o.got c st)

def OrderTerms.buyGrains (c : Clear) (st : OrderStatus) (o : OrderTerms) : Nat :=
  if o.sell then 0 else o.fillGrains c st

def OrderTerms.sellGrains (c : Clear) (st : OrderStatus) (o : OrderTerms) : Nat :=
  if o.sell then o.fillGrains c st else 0

def OrderTerms.moneyIn (o : OrderTerms) : Nat :=
  if o.sell then 0 else o.escrowAmount.toNat

def OrderTerms.goodsIn (o : OrderTerms) : Nat :=
  if o.sell then o.escrowAmount.toNat else 0

/-- **Per-order uniform-price fill validity** checked by `ClosingBook`. -/
structure UniformFillValid (l : Ladder) (c : Clear) (o : OrderTerms) (st : OrderStatus)
    (filledGrains outMoney outGoods : Nat) : Prop where
  fillEq : filledGrains = o.fillGrains c st
  fillBounded : filledGrains ≤ o.lots.toNat * grains
  limitOk : 0 < filledGrains →
    (if o.sell then o.limitTick.toNat ≤ c.tick.toNat else c.tick.toNat ≤ o.limitTick.toNat)
  priceImprovement : 0 < filledGrains →
    (if o.sell then ladderPrice l o.limitTick.toNat ≤ c.price.toNat
     else c.price.toNat ≤ ladderPrice l o.limitTick.toNat)
  spentLe : o.spent c st ≤ o.escrowAmount.toNat
  moneyEq : outMoney = (o.mintNotes c st).1
  goodsEq : outGoods = (o.mintNotes c st).2

/-- **Deterministic malformed-share refund fallback**: `0` fill, `100%` principal returned in its
original asset, and bounded spoiler fee charged strictly from the separate `feeDeposit`. -/
structure RefundFallback (c : Clear) (o : OrderTerms) (feeDeposit spoilerFee : Nat)
    (filledGrains outMoney outGoods feeCharged feeRefund : Nat) : Prop where
  zeroFill : filledGrains = 0
  fullPrincipal : (outMoney, outGoods) =
    if o.sell then (0, o.escrowAmount.toNat) else (o.escrowAmount.toNat, 0)
  matchesMint : (outMoney, outGoods) = o.mintNotes c .malformed
  spoilerCharged : feeCharged = min spoilerFee feeDeposit
  feeReturned : feeRefund = feeDeposit - feeCharged
  feeConserved : feeCharged + feeRefund = feeDeposit

theorem grainShare_le_grains {l : Ladder} {c : Clear} (hp : LadderPriced l c)
    (st : OrderStatus) (o : OrderTerms) :
    o.grainShare c st ≤ grains := by
  have hkb := hp.kBuyLe
  have hks := hp.kSellLe
  cases st with
  | malformed => exact Nat.zero_le _
  | active =>
    unfold OrderTerms.grainShare
    cases o.sell
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact Nat.le_refl _
      · split <;> omega
    · simp only [↓reduceIte]
      split
      · exact Nat.le_refl _
      · split <;> omega

theorem grainShare_pos_limit {c : Clear} {st : OrderStatus} {o : OrderTerms}
    (hpos : 0 < o.grainShare c st) :
    if o.sell then o.limitTick.toNat ≤ c.tick.toNat else c.tick.toNat ≤ o.limitTick.toNat := by
  cases st with
  | malformed => simp [OrderTerms.grainShare] at hpos
  | active =>
    unfold OrderTerms.grainShare at hpos
    cases hs : o.sell
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      split at hpos
      · omega
      · split at hpos <;> omega
    · simp only [hs, ↓reduceIte] at hpos ⊢
      split at hpos
      · omega
      · split at hpos <;> omega

theorem ladderPrice_mono (l : Ladder) {t1 t2 : Nat} (h : t1 ≤ t2) :
    ladderPrice l t1 ≤ ladderPrice l t2 := by
  unfold ladderPrice
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem spent_le_escrow_active {l : Ladder} {c : Clear} (hp : LadderPriced l c)
    {o : OrderTerms} (hf : o.WellFunded l) :
    o.spent c .active ≤ o.escrowAmount.toNat := by
  unfold OrderTerms.spent OrderTerms.fillGrains
  by_cases hz : o.grainShare c .active = 0
  · rw [hz, Nat.mul_zero, Nat.zero_mul]; exact Nat.zero_le _
  · have hpos : 0 < o.grainShare c .active := Nat.pos_of_ne_zero hz
    have hlim := grainShare_pos_limit hpos
    have hsh : o.grainShare c .active ≤ grains := grainShare_le_grains hp .active o
    have hunit : (if o.sell then c.size.toNat else c.price.toNat) ≤ o.unitAtLimit l := by
      unfold OrderTerms.unitAtLimit
      cases hs : o.sell
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hlim ⊢
        rw [hp.priceEq]
        exact ladderPrice_mono l hlim
      · simp only [↓reduceIte, hp.sizeEq]
        exact Nat.le_refl _
    have hstep1 : o.grainShare c .active * (if o.sell then c.size.toNat else c.price.toNat) ≤
        o.collateralPerLot.toNat :=
      Nat.le_trans (Nat.mul_le_mul hsh hunit) hf.collateralCovers
    calc o.lots.toNat * o.grainShare c .active * (if o.sell then c.size.toNat else c.price.toNat)
        = o.lots.toNat * (o.grainShare c .active * (if o.sell then c.size.toNat else c.price.toNat)) :=
          Nat.mul_assoc _ _ _
      _ ≤ o.lots.toNat * o.collateralPerLot.toNat := Nat.mul_le_mul_left _ hstep1
      _ ≤ o.escrowAmount.toNat := hf.escrowCovers

/-- Constructive establishment of `UniformFillValid` for every active well-funded order OR
any malformed order (even if malformed terms were underfunded!). -/
theorem uniformFillValid_of_terms {l : Ladder} {c : Clear} (hp : LadderPriced l c)
    {o : OrderTerms} {st : OrderStatus}
    (hfund : st = .active → o.WellFunded l) :
    UniformFillValid l c o st (o.fillGrains c st) (o.mintNotes c st).1 (o.mintNotes c st).2 where
  fillEq := rfl
  fillBounded := Nat.mul_le_mul_left _ (grainShare_le_grains hp st o)
  limitOk hpos := by
    have hsh : 0 < o.grainShare c st := by
      unfold OrderTerms.fillGrains at hpos
      by_cases h : o.grainShare c st = 0
      · rw [h, Nat.mul_zero] at hpos; omega
      · omega
    exact grainShare_pos_limit hsh
  priceImprovement hpos := by
    have hsh : 0 < o.grainShare c st := by
      unfold OrderTerms.fillGrains at hpos
      by_cases h : o.grainShare c st = 0
      · rw [h, Nat.mul_zero] at hpos; omega
      · omega
    have hlim := grainShare_pos_limit hsh
    rw [hp.priceEq]
    cases hs : o.sell
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hlim ⊢
      exact ladderPrice_mono l hlim
    · simp only [hs, ↓reduceIte] at hlim ⊢
      exact ladderPrice_mono l hlim
  spentLe := by
    cases st with
    | active => exact spent_le_escrow_active hp (hfund rfl)
    | malformed => simp [OrderTerms.spent, OrderTerms.fillGrains, OrderTerms.grainShare]
  moneyEq := rfl
  goodsEq := rfl

/-- **Deterministic malformed-share refund fallback theorem**: any malformed order receives `0`
fill, `100%` principal refund in its escrow asset (zero principal loss regardless of clearing `c`),
and bounded spoiler fee conservation. -/
theorem compact_dark_malformed_refund_fallback (c : Clear) (o : OrderTerms)
    (feeDeposit spoilerFee : Nat) :
    RefundFallback c o feeDeposit spoilerFee 0 (o.mintNotes c .malformed).1
      (o.mintNotes c .malformed).2 (min spoilerFee feeDeposit)
      (feeDeposit - min spoilerFee feeDeposit) where
  zeroFill := rfl
  fullPrincipal := by
    simp only [OrderTerms.mintNotes, OrderTerms.got, OrderTerms.spent, OrderTerms.fillGrains,
      OrderTerms.grainShare, Nat.mul_zero, Nat.zero_mul, Nat.sub_zero]
  matchesMint := rfl
  spoilerCharged := rfl
  feeReturned := rfl
  feeConserved := Nat.add_sub_of_le (Nat.min_le_right spoilerFee feeDeposit)

/-- **Limit-price & fill-bound guarantee**: every valid fill satisfies `0 ≤ fill ≤ lots * 256`
and strict limit-price improvement (`side=buy → c.tick ≤ limitTick ∧ c.price ≤ ladderPrice limitTick`,
`side=sell → limitTick ≤ c.tick ∧ ladderPrice limitTick ≤ c.price`). -/
theorem compact_dark_fill_respects_limit {l : Ladder} {c : Clear} {o : OrderTerms}
    {st : OrderStatus} {filledGrains outMoney outGoods : Nat}
    (hv : UniformFillValid l c o st filledGrains outMoney outGoods) :
    filledGrains ≤ o.lots.toNat * grains ∧
    (0 < filledGrains →
      (o.sell = false → c.tick.toNat ≤ o.limitTick.toNat ∧
        c.price.toNat ≤ ladderPrice l o.limitTick.toNat) ∧
      (o.sell = true → o.limitTick.toNat ≤ c.tick.toNat ∧
        ladderPrice l o.limitTick.toNat ≤ c.price.toNat)) := by
  refine ⟨hv.fillBounded, fun hpos => ⟨fun hbuy => ?_, fun hsell => ?_⟩⟩
  · have h1 := hv.limitOk hpos
    have h2 := hv.priceImprovement hpos
    simp only [hbuy, Bool.false_eq_true, ↓reduceIte] at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := hv.limitOk hpos
    have h2 := hv.priceImprovement hpos
    simp only [hsell, ↓reduceIte] at h1 h2
    exact ⟨h1, h2⟩

/-- Per-order exact accounting identity for money and goods. -/
theorem OrderTerms.balance {c : Clear} {st : OrderStatus} {o : OrderTerms}
    (h : o.spent c st ≤ o.escrowAmount.toNat) :
    (o.mintNotes c st).1 + o.buyGrains c st * c.price.toNat =
      o.moneyIn + o.sellGrains c st * c.price.toNat ∧
    (o.mintNotes c st).2 + o.sellGrains c st * c.size.toNat =
      o.goodsIn + o.buyGrains c st * c.size.toNat := by
  unfold OrderTerms.spent at h
  unfold OrderTerms.mintNotes OrderTerms.buyGrains OrderTerms.sellGrains
    OrderTerms.moneyIn OrderTerms.goodsIn OrderTerms.got OrderTerms.spent
  cases hs : o.sell
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at h ⊢
    exact ⟨Nat.sub_add_cancel h, trivial⟩
  · simp only [hs, ↓reduceIte, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at h ⊢
    exact ⟨trivial, Nat.sub_add_cancel h⟩

/-! ## 4. `CompactDarkBatchCert`, `BatchConservation` & 100%-Corrupt-Committee Safety -/

/-- One settled slot inside a `CompactDarkBatchCert` verified by `ClosingBook`. -/
structure BatchEntry where
  terms : OrderTerms
  status : OrderStatus
  filledGrains : Nat
  outMoneyWord : Word
  outGoodsWord : Word
  escrowCm : List Word
  outMoneyCm : List Word
  outGoodsCm : List Word
  feeDeposit : Nat
  feeCharged : Nat
  feeRefund : Nat
  deriving DecidableEq

/-- Published 12-word slot tuple `(escrowCm, outMoneyCm, outGoodsCm)`. -/
def BatchEntry.slot (e : BatchEntry) : Slot :=
  (e.escrowCm, e.outMoneyCm, e.outGoodsCm)

/-- Per-entry validity relation enforced by `ClosingBook`. -/
structure EntryValid (m : Market) (l : Ladder) (c : Clear) (spoilerFee : Nat)
    (e : BatchEntry) : Prop where
  shaped : e.terms.Shaped
  fundedIfActive : e.status = .active → e.terms.WellFunded l
  fillValid : UniformFillValid l c e.terms e.status e.filledGrains
    e.outMoneyWord.toNat e.outGoodsWord.toNat
  escrowEq : e.escrowCm = e.terms.escrowNote m
  moneyCmEq : e.outMoneyCm = e.terms.moneyNote m e.outMoneyWord
  goodsCmEq : e.outGoodsCm = e.terms.goodsNote m e.outGoodsWord
  feeRule : e.feeCharged = (match e.status with
    | .active => 0
    | .malformed => min spoilerFee e.feeDeposit)
  feeRefundEq : e.feeRefund = e.feeDeposit - e.feeCharged

def totalBuyGrains (c : Clear) (entries : List BatchEntry) : Nat :=
  (entries.map fun e => e.terms.buyGrains c e.status).sum

def totalSellGrains (c : Clear) (entries : List BatchEntry) : Nat :=
  (entries.map fun e => e.terms.sellGrains c e.status).sum

def totalMoneyIn (entries : List BatchEntry) : Nat :=
  (entries.map fun e => e.terms.moneyIn).sum

def totalGoodsIn (entries : List BatchEntry) : Nat :=
  (entries.map fun e => e.terms.goodsIn).sum

def totalMoneyOut (entries : List BatchEntry) : Nat :=
  (entries.map fun e => e.outMoneyWord.toNat).sum

def totalGoodsOut (entries : List BatchEntry) : Nat :=
  (entries.map fun e => e.outGoodsWord.toNat).sum

def totalFeeDeposit (entries : List BatchEntry) : Nat :=
  (entries.map fun e => e.feeDeposit).sum

def totalFeeCharged (entries : List BatchEntry) : Nat :=
  (entries.map fun e => e.feeCharged).sum

def totalFeeRefund (entries : List BatchEntry) : Nat :=
  (entries.map fun e => e.feeRefund).sum

/-- Computable distinctness check for escrow commitments (prevents duplicate-entry double-minting). -/
def allDistinct : List (List Word) → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && allDistinct xs

theorem allDistinct_singleton (x : List Word) : allDistinct [x] = true := rfl

theorem allDistinct_dup (x : List Word) : allDistinct [x, x] = false := by
  simp [allDistinct]

theorem nodup_of_allDistinct : ∀ l : List (List Word), allDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    unfold allDistinct at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_allDistinct xs h.2⟩
    intro hmem
    have helem : xs.elem x = true := List.elem_eq_true_of_mem hmem
    rw [helem] at h
    exact Bool.false_ne_true h.1.symm

/-- **Whole-batch `ClosingBook` acceptance predicate (`BatchConservation`)**:
Checks market & ladder pricing, distinctness of spent `escrowCm`s (blocking duplicate-entry
double-minting), every slot's `intentCommitment -> (outMoneyCm, outGoodsCm)` fill/refund
equations, exact uniform clearing totals `(totalBought, totalSold)`, and AMM/ladder border grain
balance `totalBought + d.out = totalSold + d.into`.
(The outer `ClosingBook` / `Pool5Spend` layer pins `(m, l, spoilerFee, d)` and matches
`entries.map (·.escrowCm)` and `feeDeposit` one-to-one against the locked spent notes.) -/
structure BatchConservation (m : Market) (l : Ladder) (c : Clear) (d : Border)
    (spoilerFee totalBought totalSold : Nat) (entries : List BatchEntry) : Prop where
  marketShaped : m.Shaped
  priced : LadderPriced l c
  uniqueEscrows : (entries.map (·.escrowCm)).Nodup
  canonicalBorder : d.into = 0#64 ∨ d.out = 0#64
  each : ∀ e ∈ entries, EntryValid m l c spoilerFee e
  boughtEq : totalBuyGrains c entries = totalBought
  soldEq : totalSellGrains c entries = totalSold
  borderEven : totalBought + d.out.toNat = totalSold + d.into.toNat

/-- Computable `ClosingBook` checker for `EntryValid`. -/
def checkEntryValid (m : Market) (l : Ladder) (c : Clear) (spoilerFee : Nat)
    (e : BatchEntry) : Bool :=
  let expFill := e.terms.fillGrains c e.status
  let expMint := e.terms.mintNotes c e.status
  let expFee := match e.status with | .active => 0 | .malformed => min spoilerFee e.feeDeposit
  checkOrderShaped e.terms &&
  (match e.status with | .active => checkOrderWellFunded l e.terms | .malformed => true) &&
  decide (e.filledGrains = expFill) &&
  decide (e.outMoneyWord.toNat = expMint.1) &&
  decide (e.outGoodsWord.toNat = expMint.2) &&
  (e.escrowCm == e.terms.escrowNote m) &&
  (e.outMoneyCm == e.terms.moneyNote m e.outMoneyWord) &&
  (e.outGoodsCm == e.terms.goodsNote m e.outGoodsWord) &&
  decide (e.feeCharged = expFee) &&
  decide (e.feeRefund = e.feeDeposit - expFee)

theorem entryValid_of_check {m : Market} {l : Ladder} {c : Clear} {spoilerFee : Nat}
    {e : BatchEntry} (hp : LadderPriced l c)
    (h : checkEntryValid m l c spoilerFee e = true) :
    EntryValid m l c spoilerFee e := by
  unfold checkEntryValid at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hSh, hF⟩, hFill⟩, hMon⟩, hGds⟩, hEsc⟩, hMCm⟩, hGCm⟩, hFeeC⟩, hFeeR⟩ := h
  have hFund : e.status = .active → e.terms.WellFunded l := by
    intro ha; rw [ha] at hF; exact OrderTerms.wellFunded_of_check hF
  have hU := uniformFillValid_of_terms hp hFund
  rw [← hFill, ← hMon, ← hGds] at hU
  exact ⟨OrderTerms.shaped_of_check hSh, hFund, hU, hEsc, hMCm, hGCm, hFeeC,
    by rw [hFeeR, hFeeC]⟩

/-- Computable `ClosingBook` verifier for `BatchConservation`. -/
def checkBatchConservation (m : Market) (l : Ladder) (c : Clear) (d : Border)
    (spoilerFee totalBought totalSold : Nat) (entries : List BatchEntry) : Bool :=
  checkMarketShaped m &&
  checkLadderPriced l c &&
  ((d.into == 0#64) || (d.out == 0#64)) &&
  decide (totalBuyGrains c entries = totalBought) &&
  decide (totalSellGrains c entries = totalSold) &&
  decide (totalBought + d.out.toNat = totalSold + d.into.toNat) &&
  allDistinct (entries.map (·.escrowCm)) &&
  entries.all (checkEntryValid m l c spoilerFee)

/-- Soundness of the computable `ClosingBook` checker: acceptance establishes `BatchConservation`. -/
theorem batchConservation_of_check {m : Market} {l : Ladder} {c : Clear} {d : Border}
    {spoilerFee totalBought totalSold : Nat} {entries : List BatchEntry}
    (h : checkBatchConservation m l c d spoilerFee totalBought totalSold entries = true) :
    BatchConservation m l c d spoilerFee totalBought totalSold entries := by
  unfold checkBatchConservation at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hM, hP⟩, hCanon⟩, hB⟩, hS⟩, hE⟩, hUniq⟩, hAll⟩ := h
  have hp := ladderPriced_of_check hP
  exact ⟨marketShaped_of_check hM, hp, nodup_of_allDistinct _ hUniq, hCanon,
    fun e he => entryValid_of_check hp (hAll e he), hB, hS, hE⟩

private theorem entries_balance_sum {m : Market} {l : Ladder} {c : Clear} {spoilerFee : Nat} :
    ∀ entries : List BatchEntry, (∀ e ∈ entries, EntryValid m l c spoilerFee e) →
      totalMoneyOut entries + totalBuyGrains c entries * c.price.toNat =
        totalMoneyIn entries + totalSellGrains c entries * c.price.toNat ∧
      totalGoodsOut entries + totalSellGrains c entries * c.size.toNat =
        totalGoodsIn entries + totalBuyGrains c entries * c.size.toNat ∧
      totalFeeCharged entries + totalFeeRefund entries = totalFeeDeposit entries
  | [], _ => by
    simp [totalMoneyOut, totalMoneyIn, totalGoodsOut, totalGoodsIn,
      totalBuyGrains, totalSellGrains, totalFeeCharged, totalFeeRefund, totalFeeDeposit]
  | e :: es, h => by
    have he := h e List.mem_cons_self
    have hes := entries_balance_sum es fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hbal := OrderTerms.balance he.fillValid.spentLe
    have hM := he.fillValid.moneyEq
    have hG := he.fillValid.goodsEq
    have hFeeLe : e.feeCharged ≤ e.feeDeposit := by
      rw [he.feeRule]
      cases e.status with
      | active => exact Nat.zero_le _
      | malformed => exact Nat.min_le_right _ _
    have hFeeSum : e.feeCharged + e.feeRefund = e.feeDeposit := by
      rw [he.feeRefundEq]; omega
    simp only [totalMoneyOut, totalMoneyIn, totalGoodsOut, totalGoodsIn,
      totalBuyGrains, totalSellGrains, totalFeeCharged, totalFeeRefund, totalFeeDeposit,
      List.map_cons, List.sum_cons, Nat.add_mul] at hes ⊢
    omega

/-- **Whole-Batch Exact Value Conservation (`compact_dark_batch_conserves_value`)**:
In every `BatchConservation`-accepted batch, money, goods, and spoiler-fee escrows balance to the
exact atom alongside the AMM/ladder border residual `d`, with zero minting and zero rounding loss! -/
theorem compact_dark_batch_conserves_value {m : Market} {l : Ladder} {c : Clear} {d : Border}
    {spoilerFee totalBought totalSold : Nat} {entries : List BatchEntry}
    (ok : BatchConservation m l c d spoilerFee totalBought totalSold entries) :
    totalMoneyOut entries + d.into.toNat * c.price.toNat =
      totalMoneyIn entries + d.out.toNat * c.price.toNat ∧
    totalGoodsOut entries + d.out.toNat * c.size.toNat =
      totalGoodsIn entries + d.into.toNat * c.size.toNat ∧
    totalFeeCharged entries + totalFeeRefund entries = totalFeeDeposit entries ∧
    totalBuyGrains c entries = totalBought ∧
    totalSellGrains c entries = totalSold := by
  obtain ⟨hM, hG, hF⟩ := entries_balance_sum entries ok.each
  have hB := ok.boughtEq
  have hS := ok.soldEq
  have hEv := ok.borderEven
  have hp := congrArg (· * c.price.toNat) hEv
  have hs := congrArg (· * c.size.toNat) hEv
  rw [← hB, ← hS] at hp hs
  simp only [Nat.add_mul] at hp hs
  refine ⟨?_, ?_, hF, hB, hS⟩ <;> omega

/-- Expected opened `DRGPOOL5` output notes for an `OrderTerms` under clearing `c` and status `st`. -/
def OrderTerms.expectedMoneyOpened (m : Market) (c : Clear) (st : OrderStatus)
    (o : OrderTerms) : Opened :=
  ⟨m.money, BitVec.ofNat 64 (o.mintNotes c st).1, o.moneyOwner, none4, o.saltOut⟩

def OrderTerms.expectedGoodsOpened (m : Market) (c : Clear) (st : OrderStatus)
    (o : OrderTerms) : Opened :=
  ⟨m.goods, BitVec.ofNat 64 (o.mintNotes c st).2, o.goodsOwner, none4, o.saltOut⟩

/-- **100%-Corrupt-Committee Non-Custodial Safety (`compact_dark_no_theft_under_dishonest_committee`)**:
Even if **100% of the committee is malicious** and chooses an arbitrary `LadderPriced` clearing `c`,
arbitrary active/malformed status, and arbitrary batch entries accepted by `ClosingBook`
(`BatchConservation`), for EVERY honest trader's escrow note `o.escrowNote m` included in `entries`:
- Either two named 1-block `TurboSHAKE256` sponge queries collide (`TraceCollision`), OR:
  1. Both output commitments `(e.outMoneyCm, e.outGoodsCm)` are the **exact** `DRGPOOL5` notes
     payable strictly to `o.moneyOwner` and `o.goodsOwner` with salt `o.saltOut` (and any opening
     to a different owner, asset, amount, tag, or salt yields an explicit `TraceCollision`!).
  2. The fill respects `o`'s limit tick and lot cap (`0 ≤ filled ≤ o.lots * 256`,
     `side=buy → c.tick ≤ o.limitTick`, `side=sell → o.limitTick ≤ c.tick`, and exact price
     improvement on `l`).
  3. If `e.status = .malformed` (or `filled = 0`), the trader receives **100% full principal
     refund** in their exact escrow asset (`0` principal stolen!).
  4. The trader's exchange conserves value to the exact atom at `c`, AND the whole batch conserves
     money, goods, and fees (closing the `> f` corrupt-committee vault-insolvency attack!). -/
theorem compact_dark_no_theft_under_dishonest_committee
    {m : Market} {l : Ladder} {c : Clear} {d : Border}
    {spoilerFee totalBought totalSold : Nat} {entries : List BatchEntry}
    (ok : BatchConservation m l c d spoilerFee totalBought totalSold entries)
    {o : OrderTerms} (ho : o.Shaped)
    {e : BatchEntry} (hmem : e ∈ entries) (hEsc : e.escrowCm = o.escrowNote m) :
    (e.outMoneyCm = (o.expectedMoneyOpened m c e.status).commit ∧
     e.outGoodsCm = (o.expectedGoodsOpened m c e.status).commit ∧
     (∀ z : Opened, z.Shaped → z.commit = e.outMoneyCm →
       z = o.expectedMoneyOpened m c e.status ∨
       TraceCollision [z.query, (o.expectedMoneyOpened m c e.status).query]) ∧
     (∀ z : Opened, z.Shaped → z.commit = e.outGoodsCm →
       z = o.expectedGoodsOpened m c e.status ∨
       TraceCollision [z.query, (o.expectedGoodsOpened m c e.status).query]) ∧
     UniformFillValid l c o e.status e.filledGrains e.outMoneyWord.toNat e.outGoodsWord.toNat ∧
     (e.status = .malformed →
       RefundFallback c o e.feeDeposit spoilerFee e.filledGrains
         e.outMoneyWord.toNat e.outGoodsWord.toNat e.feeCharged e.feeRefund) ∧
     (e.outMoneyWord.toNat + o.buyGrains c e.status * c.price.toNat =
       o.moneyIn + o.sellGrains c e.status * c.price.toNat) ∧
     (e.outGoodsWord.toNat + o.sellGrains c e.status * c.size.toNat =
       o.goodsIn + o.buyGrains c e.status * c.size.toNat) ∧
     (totalMoneyOut entries + d.into.toNat * c.price.toNat =
       totalMoneyIn entries + d.out.toNat * c.price.toNat) ∧
     (totalGoodsOut entries + d.out.toNat * c.size.toNat =
       totalGoodsIn entries + d.into.toNat * c.size.toNat)) ∨
    ∃ j : OrderTerms, TraceCollision (o.escrowQueries m ++ j.escrowQueries m) := by
  have hev := ok.each e hmem
  have hEscEq : o.escrowNote m = e.terms.escrowNote m := hEsc.symm.trans hev.escrowEq
  rcases escrowNote_inj ok.marketShaped ho hev.shaped hEscEq with rfl | hcol
  · left
    have hMW : e.outMoneyWord = BitVec.ofNat 64 (e.terms.mintNotes c e.status).1 := by
      rw [← hev.fillValid.moneyEq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hGW : e.outGoodsWord = BitVec.ofNat 64 (e.terms.mintNotes c e.status).2 := by
      rw [← hev.fillValid.goodsEq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hMCm : e.outMoneyCm = (e.terms.expectedMoneyOpened m c e.status).commit := by
      rw [hev.moneyCmEq, hMW]; rfl
    have hGCm : e.outGoodsCm = (e.terms.expectedGoodsOpened m c e.status).commit := by
      rw [hev.goodsCmEq, hGW]; rfl
    have hMSh : (e.terms.expectedMoneyOpened m c e.status).Shaped :=
      ⟨ok.marketShaped.money, ho.moneyOwner, rfl, ho.saltOut⟩
    have hGSh : (e.terms.expectedGoodsOpened m c e.status).Shaped :=
      ⟨ok.marketShaped.goods, ho.goodsOwner, rfl, ho.saltOut⟩
    have hBal := OrderTerms.balance hev.fillValid.spentLe
    have hCons := compact_dark_batch_conserves_value ok
    refine ⟨hMCm, hGCm, ?_, ?_, hev.fillValid, ?_, ?_, ?_, hCons.1, hCons.2.1⟩
    · intro z hz hzc
      exact Opened.commit_inj hz hMSh (hzc.trans hMCm)
    · intro z hz hzc
      exact Opened.commit_inj hz hGSh (hzc.trans hGCm)
    · intro hmal
      have hrf := compact_dark_malformed_refund_fallback c e.terms e.feeDeposit spoilerFee
      have hfEq : e.filledGrains = 0 := by
        rw [hev.fillValid.fillEq, hmal]; rfl
      have hmEq : e.outMoneyWord.toNat = (e.terms.mintNotes c .malformed).1 := by
        rw [hev.fillValid.moneyEq, hmal]
      have hgEq : e.outGoodsWord.toNat = (e.terms.mintNotes c .malformed).2 := by
        rw [hev.fillValid.goodsEq, hmal]
      have hfcEq : e.feeCharged = min spoilerFee e.feeDeposit := by
        rw [hev.feeRule, hmal]
      have hfrEq : e.feeRefund = e.feeDeposit - min spoilerFee e.feeDeposit := by
        rw [hev.feeRefundEq, hfcEq]
      rw [hfEq, hmEq, hgEq, hfcEq, hfrEq]
      exact hrf
    · rw [hev.fillValid.moneyEq]; exact hBal.1
    · rw [hev.fillValid.goodsEq]; exact hBal.2
  · exact .inr ⟨e.terms, hcol⟩

/-- **Uniform 2-note on-chain output shape**: filled, partially filled, unfilled, and malformed-
refunded orders ALL emit identical `(4, 4, 4)` commitment tuples (`2` uniform `DRGPOOL5` output
notes per order, `12` words per slot), revealing neither side, fill, nor malformedness in shape. -/
theorem compact_dark_uniform_two_note_shape {m : Market} {l : Ladder} {c : Clear} {d : Border}
    {spoilerFee totalBought totalSold : Nat} {entries : List BatchEntry}
    (ok : BatchConservation m l c d spoilerFee totalBought totalSold entries) :
    (∀ e ∈ entries, Slot.Shaped e.slot) ∧
    (entries.flatMap fun e => [e.outMoneyCm, e.outGoodsCm]).length = 2 * entries.length := by
  refine ⟨fun e he => ?_, ?_⟩
  · have hev := ok.each e he
    refine ⟨?_, ?_, ?_⟩
    · rw [BatchEntry.slot, hev.escrowEq]; exact hash32Lo_length _ _
    · rw [BatchEntry.slot, hev.moneyCmEq]; exact hash32Lo_length _ _
    · rw [BatchEntry.slot, hev.goodsCmEq]; exact hash32Lo_length _ _
  · clear ok
    induction entries with
    | nil => rfl
    | cons _ es ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega

/-! ## 5. Kernel-Verified Mixed-Batch Example & Adversarial `#tooth` Refutations -/

namespace Example

def tag4 (n : Nat) : List Word := List.replicate 4 (BitVec.ofNat 64 n)
def salt3 (n : Nat) : List Word := List.replicate 3 (BitVec.ofNat 64 n)

def market : Market := ⟨tag4 9, tag4 1, tag4 2⟩
def ladder : Ladder := ⟨10#64, 1#64, 10#64, 1000#64⟩
def clear60 : Clear := ⟨60#64, 70#64, 10#64, 128#64, 256#64⟩

def mkTerms (sell : Bool) (tick lots escrow id : Nat) : OrderTerms :=
  let unit := if sell then 10 else 10 + tick
  { sell := sell
  , limitTick := BitVec.ofNat 64 tick
  , lots := BitVec.ofNat 64 lots
  , collateralPerLot := BitVec.ofNat 64 (grains * unit)
  , escrowAmount := BitVec.ofNat 64 escrow
  , feeCm := tag4 (100 + id)
  , moneyOwner := tag4 (200 + id)
  , goodsOwner := tag4 (300 + id)
  , saltOut := salt3 (400 + id)
  , escrowOwner := tag4 (500 + id)
  , saltIn := salt3 (600 + id)
  , blinding := tag4 (700 + id) }

def mkEntry (o : OrderTerms) (st : OrderStatus) (feeDep spoilerFee : Nat) : BatchEntry :=
  let fill := o.fillGrains clear60 st
  let mint := o.mintNotes clear60 st
  let mw := BitVec.ofNat 64 mint.1
  let gw := BitVec.ofNat 64 mint.2
  let fc := match st with | .active => 0 | .malformed => min spoilerFee feeDep
  { terms := o
  , status := st
  , filledGrains := fill
  , outMoneyWord := mw
  , outGoodsWord := gw
  , escrowCm := o.escrowNote market
  , outMoneyCm := o.moneyNote market mw
  , outGoodsCm := o.goodsNote market gw
  , feeDeposit := feeDep
  , feeCharged := fc
  , feeRefund := feeDep - fc }

/-- Five-order batch at `tick* = 60` (`price = 70`, `size = 10`, `kBuy = 128`, `kSell = 256`):
  1. Buy `1` lot @ tick `70` (active, full fill `256` grains, price improvement `80 -> 70`)
  2. Buy `2` lots @ tick `60` (active, 50% partial fill `256` grains)
  3. Sell `2` lots @ tick `50` (active, full fill `512` grains, price improvement `60 -> 70`)
  4. Buy `1` lot @ tick `40` (active, unfilled `0` grains -> full refund)
  5. Sell `3` lots @ tick `50` (malformed Shamir shares -> `0` fill, 100% principal refund, spoiler fee `500` charged) -/
def buyFull : OrderTerms := mkTerms false 70 1 (256 * 80) 1
def buyPart : OrderTerms := mkTerms false 60 2 (2 * 256 * 70) 2
def sellFull : OrderTerms := mkTerms true 50 2 (2 * 256 * 10) 3
def buyMiss : OrderTerms := mkTerms false 40 1 (256 * 50) 4
def sellMalformed : OrderTerms := mkTerms true 50 3 (3 * 256 * 10) 5

def mixedBatch : List BatchEntry :=
  [ mkEntry buyFull .active 1000 500
  , mkEntry buyPart .active 1000 500
  , mkEntry sellFull .active 1000 500
  , mkEntry buyMiss .active 1000 500
  , mkEntry sellMalformed .malformed 1000 500 ]

private theorem checkEntryValid_mkEntry {o : OrderTerms} {st : OrderStatus} {feeDep spoilerFee : Nat}
    (hSh : checkOrderShaped o = true)
    (hF : (match st with | .active => checkOrderWellFunded ladder o | .malformed => true) = true)
    (hM : (o.mintNotes clear60 st).1 < 2 ^ 64)
    (hG : (o.mintNotes clear60 st).2 < 2 ^ 64) :
    checkEntryValid market ladder clear60 spoilerFee (mkEntry o st feeDep spoilerFee) = true := by
  unfold checkEntryValid mkEntry
  dsimp only
  rw [hSh, hF, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hM, Nat.mod_eq_of_lt hG]
  simp only [beq_self_eq_true, decide_true, Bool.and_true]

/-- Constructive acceptance of a single-order refund batch (`checkBatchConservation = true`
with zero hash reduction), establishing `BatchConservation` unconditionally. -/
theorem single_malformed_refund_batch_valid :
    BatchConservation market ladder clear60 ⟨0#64, 0#64⟩ 500 0 0
      [mkEntry sellMalformed .malformed 1000 500] := by
  have h5 : checkEntryValid market ladder clear60 500 (mkEntry sellMalformed .malformed 1000 500) = true :=
    checkEntryValid_mkEntry (by decide) rfl (by decide) (by decide)
  have hchk : checkBatchConservation market ladder clear60 ⟨0#64, 0#64⟩ 500 0 0
      [mkEntry sellMalformed .malformed 1000 500] = true := by
    unfold checkBatchConservation
    simp only [List.map_cons, List.map_nil, allDistinct_singleton, List.all_cons, List.all_nil,
      h5, Bool.and_true]
    decide
  exact batchConservation_of_check hchk

private theorem distinct_or_collision {a b : OrderTerms}
    (ha : a.Shaped) (hb : b.Shaped) (hne : a ≠ b) :
    a.escrowNote market ≠ b.escrowNote market ∨
      TraceCollision (a.escrowQueries market ++ b.escrowQueries market) := by
  by_cases h : a.escrowNote market = b.escrowNote market
  · rcases escrowNote_inj (marketShaped_of_check (by decide)) ha hb h with rfl | hcol
    · exact absurd rfl hne
    · exact .inr hcol
  · exact .inl h

private theorem mem_escrow_or_collision {x : OrderTerms} (hx : x.Shaped) :
    ∀ {l : List OrderTerms}, (∀ y ∈ l, y.Shaped) → x ∉ l →
      x.escrowNote market ∉ l.map (·.escrowNote market) ∨
        ∃ a b : OrderTerms, a ≠ b ∧ TraceCollision (a.escrowQueries market ++ b.escrowQueries market)
  | [], _, _ => .inl (by simp)
  | y :: ys, hSh, hNotMem => by
    have hxy : x ≠ y := fun h => hNotMem (h ▸ List.mem_cons_self)
    have hNotYs : x ∉ ys := fun h => hNotMem (List.mem_cons_of_mem _ h)
    rcases distinct_or_collision hx (hSh y List.mem_cons_self) hxy with hne | hcol
    · rcases mem_escrow_or_collision hx (fun z hz => hSh z (List.mem_cons_of_mem _ hz)) hNotYs with
        hrest | hcol2
      · refine .inl fun hm => ?_
        simp only [List.map_cons, List.mem_cons] at hm
        rcases hm with h1 | h2
        · exact hne h1
        · exact hrest h2
      · exact .inr hcol2
    · exact .inr ⟨x, y, hxy, hcol⟩

private theorem nodup_escrow_or_collision :
    ∀ {l : List OrderTerms}, (∀ x ∈ l, x.Shaped) → l.Nodup →
      (l.map (·.escrowNote market)).Nodup ∨
        ∃ a b : OrderTerms, a ≠ b ∧ TraceCollision (a.escrowQueries market ++ b.escrowQueries market)
  | [], _, _ => .inl List.nodup_nil
  | x :: xs, hSh, hNd => by
    obtain ⟨hNotIn, hNdXs⟩ := List.nodup_cons.mp hNd
    have hShXs : ∀ y ∈ xs, y.Shaped := fun y hy => hSh y (List.mem_cons_of_mem _ hy)
    rcases mem_escrow_or_collision (hSh x List.mem_cons_self) hShXs hNotIn with hHead | hcol
    · rcases nodup_escrow_or_collision hShXs hNdXs with hTail | hcol2
      · exact .inl (List.nodup_cons.mpr ⟨hHead, hTail⟩)
      · exact .inr hcol2
    · exact .inr hcol

/-- Kernel-checked acceptance of the mixed 5-order batch (filled, partial, seller, unfilled, and
malformed-share refund): either `BatchConservation` holds with exact money/goods/fee conservation,
or two distinct named orders exhibit an explicit `TurboSHAKE256` `TraceCollision`. -/
theorem mixed_batch_conserves_and_refunds :
    (BatchConservation market ladder clear60 ⟨0#64, 0#64⟩ 500 512 512 mixedBatch ∧
      totalMoneyOut mixedBatch = totalMoneyIn mixedBatch ∧
      totalGoodsOut mixedBatch = totalGoodsIn mixedBatch ∧
      totalFeeCharged mixedBatch = 500 ∧
      totalFeeRefund mixedBatch = 4500) ∨
    ∃ a b : OrderTerms, a ≠ b ∧ TraceCollision (a.escrowQueries market ++ b.escrowQueries market) := by
  have hM : market.Shaped := marketShaped_of_check (by decide)
  have hP : LadderPriced ladder clear60 := ladderPriced_of_check (by decide)
  have h1 : checkEntryValid market ladder clear60 500 (mkEntry buyFull .active 1000 500) = true :=
    checkEntryValid_mkEntry (by decide) (by decide) (by decide) (by decide)
  have h2 : checkEntryValid market ladder clear60 500 (mkEntry buyPart .active 1000 500) = true :=
    checkEntryValid_mkEntry (by decide) (by decide) (by decide) (by decide)
  have h3 : checkEntryValid market ladder clear60 500 (mkEntry sellFull .active 1000 500) = true :=
    checkEntryValid_mkEntry (by decide) (by decide) (by decide) (by decide)
  have h4 : checkEntryValid market ladder clear60 500 (mkEntry buyMiss .active 1000 500) = true :=
    checkEntryValid_mkEntry (by decide) (by decide) (by decide) (by decide)
  have h5 : checkEntryValid market ladder clear60 500 (mkEntry sellMalformed .malformed 1000 500) = true :=
    checkEntryValid_mkEntry (by decide) rfl (by decide) (by decide)
  let rawOrders : List OrderTerms := [buyFull, buyPart, sellFull, buyMiss, sellMalformed]
  have hRawSh : ∀ o ∈ rawOrders, o.Shaped := by
    intro o ho
    simp only [rawOrders, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;> exact OrderTerms.shaped_of_check (by decide)
  have hRawNd : rawOrders.Nodup := by
    simp only [rawOrders, List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, and_true]
    decide
  rcases nodup_escrow_or_collision hRawSh hRawNd with hUniqRaw | hcol
  · have hUniq : (mixedBatch.map (·.escrowCm)).Nodup := by
      simpa only [mixedBatch, mkEntry, rawOrders, List.map_cons, List.map_nil] using hUniqRaw
    have hEach : ∀ e ∈ mixedBatch, EntryValid market ladder clear60 500 e := by
      intro e he
      simp only [mixedBatch, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact entryValid_of_check hP h1
      · exact entryValid_of_check hP h2
      · exact entryValid_of_check hP h3
      · exact entryValid_of_check hP h4
      · exact entryValid_of_check hP h5
    have hbc : BatchConservation market ladder clear60 ⟨0#64, 0#64⟩ 500 512 512 mixedBatch :=
      ⟨hM, hP, hUniq, Or.inl rfl, hEach, by decide, by decide, by decide⟩
    have hcons := compact_dark_batch_conserves_value hbc
    refine .inl ⟨hbc, ?_, ?_, by decide, by decide⟩
    · have := hcons.1; simp at this; exact this
    · have := hcons.2.1; simp at this; exact this
  · exact .inr hcol

/-- **Adversarial Refutation 1**: A corrupt committee attempting to force a fill on `buyMiss`
(limit tick `40`) at `tick* = 60 > 40` is unconditionally rejected by `UniformFillValid` and
`checkBatchConservation`. -/
#tooth tooth_corrupt_worse_price_rejected :
    let badEntry : BatchEntry :=
      { mkEntry buyMiss .active 1000 500 with
        filledGrains := 256
        outMoneyWord := BitVec.ofNat 64 0
        outGoodsWord := BitVec.ofNat 64 (256 * 10) }
    ¬ UniformFillValid ladder clear60 buyMiss .active
        badEntry.filledGrains badEntry.outMoneyWord.toNat badEntry.outGoodsWord.toNat ∧
    checkBatchConservation market ladder clear60 ⟨0#64, 0#64⟩ 500 256 0 [badEntry] = false := by
  refine ⟨fun hv => ?_, by decide⟩
  have h := (compact_dark_fill_respects_limit hv).2 (by decide)
  have hle := (h.1 rfl).1
  have : ¬ ((60#64 : Word).toNat ≤ (40#64 : Word).toNat) := by decide
  exact this hle

/-- **Adversarial Refutation 2**: A corrupt committee attempting to skim even `1` unit from a
malformed order's principal refund is unconditionally rejected by `RefundFallback` and
`checkBatchConservation`. -/
#tooth tooth_corrupt_underpaid_refund_rejected :
    let orig := mkEntry sellMalformed .malformed 1000 500
    let skimmed : BatchEntry :=
      { orig with
        outGoodsWord := BitVec.ofNat 64 (sellMalformed.escrowAmount.toNat - 1)
        outGoodsCm := sellMalformed.goodsNote market (BitVec.ofNat 64 (sellMalformed.escrowAmount.toNat - 1)) }
    ¬ RefundFallback clear60 sellMalformed 1000 500
        skimmed.filledGrains skimmed.outMoneyWord.toNat skimmed.outGoodsWord.toNat
        skimmed.feeCharged skimmed.feeRefund ∧
    checkBatchConservation market ladder clear60 ⟨0#64, 0#64⟩ 500 0 0 [skimmed] = false := by
  refine ⟨fun hrf => ?_, ?_⟩
  · have fp := hrf.fullPrincipal
    have : ¬ (7679 = 7680) := by decide
    exact this (by simpa [sellMalformed, mkTerms, grains] using congrArg Prod.snd fp)
  · unfold checkBatchConservation checkEntryValid mkEntry
    simp only [List.all_cons, List.all_nil]
    have hfail : decide ((BitVec.ofNat 64 (sellMalformed.escrowAmount.toNat - 1)).toNat =
        (sellMalformed.mintNotes clear60 .malformed).2) = false := by decide
    simp only [hfail, Bool.and_false, Bool.false_and]

/-- **Adversarial Refutation 3**: A corrupt committee attempting to mint `1` unbacked grain
without matching border residual is unconditionally rejected by `BatchConservation`. -/
#tooth tooth_corrupt_inflation_rejected :
    ¬ BatchConservation market ladder clear60 ⟨0#64, 0#64⟩ 500 513 512 mixedBatch ∧
    checkBatchConservation market ladder clear60 ⟨0#64, 0#64⟩ 500 513 512 mixedBatch = false := by
  refine ⟨fun hbc => ?_, by decide⟩
  have hev := hbc.borderEven
  simp at hev

/-- **Adversarial Refutation 4**: A corrupt committee attempting to duplicate even a `0`-fill
malformed refund entry (to double-mint refund notes from one spent `escrowCm`) is unconditionally
rejected by `BatchConservation.uniqueEscrows` and `checkBatchConservation`. -/
#tooth tooth_corrupt_duplicate_escrow_rejected :
    let dup := mkEntry sellMalformed .malformed 1000 500
    ¬ BatchConservation market ladder clear60 ⟨0#64, 0#64⟩ 500 0 0 [dup, dup] ∧
    checkBatchConservation market ladder clear60 ⟨0#64, 0#64⟩ 500 0 0 [dup, dup] = false := by
  refine ⟨fun hbc => ?_, ?_⟩
  · have hu := hbc.uniqueEscrows
    simp only [List.map_cons, List.map_nil, List.nodup_cons] at hu
    exact hu.1 List.mem_cons_self
  · unfold checkBatchConservation
    simp only [List.map_cons, List.map_nil, allDistinct_dup, Bool.and_false, Bool.false_and]

/-- **Adversarial Refutation 5**: A corrupt committee attempting a two-sided border shift
`(into + 1, out + 1)` (which preserves all arithmetic balance equations!) is unconditionally
rejected by `BatchConservation.canonicalBorder` and `checkBatchConservation`. -/
#tooth tooth_corrupt_malleable_border_rejected :
    ¬ BatchConservation market ladder clear60 ⟨1#64, 1#64⟩ 500 512 512 mixedBatch ∧
    checkBatchConservation market ladder clear60 ⟨1#64, 1#64⟩ 500 512 512 mixedBatch = false := by
  refine ⟨fun hbc => ?_, by decide⟩
  rcases hbc.canonicalBorder with h | h <;> exact absurd h (by decide)

/-- **Adversarial Refutation 6**: A degenerate zero-price or zero-size ladder (which would allow
moving border goods for `0` money) is unconditionally rejected by `LadderPriced` and
`checkBatchConservation`. -/
#tooth tooth_corrupt_zero_price_ladder_rejected :
    let zeroLadder : Ladder := ⟨0#64, 0#64, 10#64, 1000#64⟩
    let zeroClear : Clear := ⟨0#64, 0#64, 10#64, 0#64, 0#64⟩
    ¬ LadderPriced zeroLadder zeroClear ∧
    checkBatchConservation market zeroLadder zeroClear ⟨0#64, 0#64⟩ 500 0 0 [] = false := by
  refine ⟨fun hp => ?_, by decide⟩
  have := hp.pricePos
  simp at this

end Example

end PanZk.Pool.CompactDarkOrder

#assert_std_axioms
  PanZk.Pool.CompactDarkOrder.OrderTerms.shaped_of_check
  PanZk.Pool.CompactDarkOrder.marketShaped_of_check
  PanZk.Pool.CompactDarkOrder.intentCommitment_inj
  PanZk.Pool.CompactDarkOrder.escrowNote_inj
  PanZk.Pool.CompactDarkOrder.packOrderQ1_lt_q1
  PanZk.Pool.CompactDarkOrder.unpackOrderQ1_packOrderQ1
  PanZk.Pool.CompactDarkOrder.compact_dark_shamir_t_minus_1_privacy
  PanZk.Pool.CompactDarkOrder.OrderTerms.wellFunded_of_check
  PanZk.Pool.CompactDarkOrder.ladderPriced_of_check
  PanZk.Pool.CompactDarkOrder.grainShare_le_grains
  PanZk.Pool.CompactDarkOrder.grainShare_pos_limit
  PanZk.Pool.CompactDarkOrder.ladderPrice_mono
  PanZk.Pool.CompactDarkOrder.spent_le_escrow_active
  PanZk.Pool.CompactDarkOrder.uniformFillValid_of_terms
  PanZk.Pool.CompactDarkOrder.compact_dark_malformed_refund_fallback
  PanZk.Pool.CompactDarkOrder.compact_dark_fill_respects_limit
  PanZk.Pool.CompactDarkOrder.OrderTerms.balance
  PanZk.Pool.CompactDarkOrder.allDistinct_singleton
  PanZk.Pool.CompactDarkOrder.allDistinct_dup
  PanZk.Pool.CompactDarkOrder.nodup_of_allDistinct
  PanZk.Pool.CompactDarkOrder.entryValid_of_check
  PanZk.Pool.CompactDarkOrder.batchConservation_of_check
  PanZk.Pool.CompactDarkOrder.compact_dark_batch_conserves_value
  PanZk.Pool.CompactDarkOrder.compact_dark_no_theft_under_dishonest_committee
  PanZk.Pool.CompactDarkOrder.compact_dark_uniform_two_note_shape
  PanZk.Pool.CompactDarkOrder.Example.single_malformed_refund_batch_valid
  PanZk.Pool.CompactDarkOrder.Example.mixed_batch_conserves_and_refunds
  PanZk.Pool.CompactDarkOrder.Example.tooth_corrupt_worse_price_rejected
  PanZk.Pool.CompactDarkOrder.Example.tooth_corrupt_underpaid_refund_rejected
  PanZk.Pool.CompactDarkOrder.Example.tooth_corrupt_inflation_rejected
  PanZk.Pool.CompactDarkOrder.Example.tooth_corrupt_duplicate_escrow_rejected
  PanZk.Pool.CompactDarkOrder.Example.tooth_corrupt_malleable_border_rejected
  PanZk.Pool.CompactDarkOrder.Example.tooth_corrupt_zero_price_ladder_rejected
