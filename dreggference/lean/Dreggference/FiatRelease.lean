-- SPDX-License-Identifier: Apache-2.0 OR MIT
/-!
# The release decision of a fiat escrow

A fiat escrow is a CoReceipt note in `DRGPOOL5` that pays out when a `pqtlsn` notary committee
endorses a statement that the agreed fiat payment happened. Its on-chain record holds a status
(`0` open, `1` released, `2` reclaimed), the committee's size `seats` and `threshold`, and a mask
`endorsed` of the seats whose signature over the record's statement has been checked. The program
gathers byte facts about the statement (`facts`, one bit per check: server, template, context,
earliest time, latest time, committee keys and shape, post-quantum key exchange) and the clock;
these functions decide, and the program links their C (`dreggference-fiat`), as it links
`D12Room`. The Rust has no copy of these rules.

What the theorems say, for every input:
* `endorse64_*`: a seat is added only while the escrow is open, only for a seat of the committee
  whose signature checked, and only once; the mask only grows.
* `release64_*`: a release happens only from open, with every statement fact, a committee whose
  threshold is a strict majority of at most four seats, and at least `threshold` distinct
  committee seats endorsed.
* `cancel64_*`: the maker never cancels a fiat escrow; a reclaim after `reclaimAfter` is possible
  only while it is open and no seat has endorsed. So once one seat endorses, the cancel path is
  closed for good, and release and reclaim exclude each other.

The facts and the signature checks are the program's (byte comparisons and `Jorts` verification).
This file imports nothing, so its C needs no other module and no Lean runtime.
-/
namespace Dreggference.FiatRelease
set_option autoImplicit false

/-- Every statement fact: server, template, context, earliest time, latest time, committee,
post-quantum group. -/
def allFacts : UInt8 := 0x7F

/-- Seats among the first four whose bit is set. -/
def count4 (m : UInt8) : UInt8 :=
  (m &&& (1 : UInt8)) + ((m >>> (1 : UInt8)) &&& (1 : UInt8)) + ((m >>> (2 : UInt8)) &&& (1 : UInt8))
    + ((m >>> (3 : UInt8)) &&& (1 : UInt8))

/-- A committee the program accepts: at most four seats, threshold a strict majority. -/
def shapeOk (seats threshold : UInt8) : Bool :=
  seats ≤ 4 && 1 ≤ threshold && threshold ≤ seats && seats < threshold + threshold

/-- `1` when the program records an escrow with this committee shape, else `0`. -/
@[export dww_fiat_shape]
def shape64 (seats threshold : UInt8) : UInt8 := if shapeOk seats threshold then 1 else 0

/-- The mask with seat `seat` added, or `0` when the endorsement is refused. -/
@[export dww_fiat_endorse]
def endorse64 (status seats endorsed seat sigOk : UInt8) : UInt8 :=
  if status == 0 && sigOk == 1 && seat < seats && seats ≤ 4
      && ((endorsed >>> seat) &&& (1 : UInt8)) == 0 then endorsed ||| ((1 : UInt8) <<< seat) else 0

/-- `1` when the escrow is released now, else `0`. -/
@[export dww_fiat_release]
def release64 (status seats threshold endorsed facts : UInt8) : UInt8 :=
  if status == 0 && facts == allFacts && shapeOk seats threshold
      && endorsed >>> seats == (0 : UInt8) && threshold ≤ count4 endorsed then 1 else 0

/-- `1` when the cancel instruction may spend the escrow note, else `0`. `ownerCancel = 1` is the
maker's cancel, `0` the reclaim after expiry. -/
@[export dww_fiat_cancel]
def cancel64 (status endorsed ownerCancel : UInt8) (now reclaimAfter : UInt64) : UInt8 :=
  if ownerCancel == 0 && status == 0 && endorsed == 0 && reclaimAfter < now then 1 else 0

theorem endorse64_open {status seats endorsed seat sigOk : UInt8}
    (h : endorse64 status seats endorsed seat sigOk ≠ 0) :
    status = 0 ∧ sigOk = 1 ∧ seat < seats ∧ seats ≤ 4 := by
  unfold endorse64 at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2⟩
  · exact absurd rfl h

/-- An admitted endorsement adds a seat not counted before and keeps every earlier one. -/
theorem endorse64_adds {status seats endorsed seat sigOk : UInt8}
    (h : endorse64 status seats endorsed seat sigOk ≠ 0) :
    endorse64 status seats endorsed seat sigOk = endorsed ||| ((1 : UInt8) <<< seat) ∧
      (endorsed >>> seat) &&& (1 : UInt8) = 0 := by
  unfold endorse64 at h ⊢
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hc, and_self, ↓reduceIte]
  · exact absurd rfl h

/-- The mask only grows: every seat endorsed before is endorsed after. -/
theorem endorse64_monotone (endorsed seat : UInt8) :
    endorsed &&& (endorsed ||| ((1 : UInt8) <<< seat)) = endorsed := by
  apply UInt8.eq_of_toBitVec_eq
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or]
  ext i
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases endorsed.toBitVec[i] <;> simp

theorem release64_open {status seats threshold endorsed facts : UInt8}
    (h : release64 status seats threshold endorsed facts = 1) :
    status = 0 ∧ facts = allFacts ∧ shapeOk seats threshold = true ∧ endorsed >>> seats = 0 ∧
      threshold ≤ count4 endorsed := by
  unfold release64 at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
  · simp at h

/-- A committee shape the program accepts has a threshold that is a strict majority. -/
theorem shapeOk_majority (seats threshold : UInt8) (h : shapeOk seats threshold = true) :
    1 ≤ threshold.toNat ∧ threshold.toNat ≤ seats.toNat ∧ seats.toNat ≤ 4 ∧
      seats.toNat < 2 * threshold.toNat := by
  unfold shapeOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h4, h1⟩, hle⟩, hlt⟩ := h
  have h4' := UInt8.le_iff_toNat_le.mp h4
  have h1' := UInt8.le_iff_toNat_le.mp h1
  have hle' := UInt8.le_iff_toNat_le.mp hle
  have hlt' := UInt8.lt_iff_toNat_lt.mp hlt
  simp only [UInt8.toNat_add] at hlt'
  simp at h4' h1'
  omega

/-- A recorded escrow's committee has at most four seats and a strict-majority threshold. -/
theorem shape64_majority {seats threshold : UInt8} (h : shape64 seats threshold = 1) :
    1 ≤ threshold.toNat ∧ threshold.toNat ≤ seats.toNat ∧ seats.toNat ≤ 4 ∧
      seats.toNat < 2 * threshold.toNat := by
  apply shapeOk_majority
  unfold shape64 at h
  split at h
  · assumption
  · simp at h

/-- A release counts at least `threshold` distinct seats of the committee, which for a recorded
shape is more than half of it. -/
theorem release64_majority {status seats threshold endorsed facts : UInt8}
    (h : release64 status seats threshold endorsed facts = 1) :
    seats.toNat < 2 * (count4 endorsed).toNat ∧ endorsed >>> seats = 0 := by
  obtain ⟨_, _, hs, hm, hc⟩ := release64_open h
  have := shapeOk_majority seats threshold hs
  have hc' := UInt8.le_iff_toNat_le.mp hc
  exact ⟨by omega, hm⟩

/-- A released escrow is open no longer: nothing releases it again, and nothing cancels it. -/
theorem released_is_final (seats threshold endorsed facts ownerCancel : UInt8)
    (now reclaimAfter : UInt64) :
    release64 1 seats threshold endorsed facts = 0 ∧
      cancel64 1 endorsed ownerCancel now reclaimAfter = 0 := by
  simp [release64, cancel64]

/-- The maker never cancels a fiat escrow. -/
theorem cancel64_owner (status endorsed : UInt8) (now reclaimAfter : UInt64) :
    cancel64 status endorsed 1 now reclaimAfter = 0 := by
  simp [cancel64]

/-- Once any seat has endorsed, the escrow cannot be reclaimed. -/
theorem cancel64_closed_once_endorsed (status endorsed ownerCancel : UInt8)
    (now reclaimAfter : UInt64) (h : endorsed ≠ 0) :
    cancel64 status endorsed ownerCancel now reclaimAfter = 0 := by
  simp [cancel64, h]

/-- A reclaim needs an open escrow, no endorsement and a clock past `reclaimAfter`. -/
theorem cancel64_reclaim {status endorsed ownerCancel : UInt8} {now reclaimAfter : UInt64}
    (h : cancel64 status endorsed ownerCancel now reclaimAfter = 1) :
    ownerCancel = 0 ∧ status = 0 ∧ endorsed = 0 ∧ reclaimAfter.toNat < now.toNat := by
  unfold cancel64 at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, UInt64.lt_iff_toNat_lt.mp hc.2⟩
  · simp at h

end Dreggference.FiatRelease
