-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryEditChild.RegistrationInput

/-!
# Producing the registration receipt judgment

Use the existing ML-DSA-44 decoder and verifier on each selected slice.
The keys come from the same arenas as the receipt opening. In particular
an existential signature over a different issuance message cannot stand
in for a reply in this frame.
-/
namespace PanZk.Zkvm.SolanaSquared.DirectoryEditChild.RegistrationInput

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (arrBytes)
open PanZk.Zkvm.MlDsa44Book
open Dsig.Emit.MlDsa (shake256)

set_option autoImplicit false

/-- Run the existing two-block verifier on an already formatted message.
A failed run alone does not supply evidence for a refusal. -/
def verifyBytes (pk msg raw : List UInt8) : Bool :=
  if pk.length ≠ pkBytes44 then false else
  match decode44 raw, expandA44 (pk.take 32) with
  | some σ, some a =>
    verifyDecoded44 2 a (pkT1_44 pk) (shake256 (shake256 pk 64 ++ msg) 64) σ.ctilde σ.z σ.h
  | _, _ => false

theorem verifyBytes_iff (pk msg raw : List UInt8) :
    verifyBytes pk msg raw = true ↔ ValidBytes44 pk msg raw := by
  by_cases size : pk.length = pkBytes44
  · cases d : decode44 raw <;> cases e : expandA44 (pk.take 32) <;>
      simp [verifyBytes, ValidBytes44, mldsa44Decoded, size, d, e]
  · simp [verifyBytes, ValidBytes44, mldsa44Decoded, size]

/-- The checked frame supplies the mask and digest. Check the roster
before using its size as an exponent. The reply at seat i starts after
one signature for every selected lower seat, even in a sparse mask. -/
def Receipts.verify (c : Receipts) (P : Permutation) (mem : Heap) (roster : ReceiptRosterVal)
    (top key : D50) (pk : List UInt8) (seat : Fin 10 → Word) : Bool :=
  decide (2 ≤ roster.threshold.toNat ∧ roster.threshold.toNat ≤ roster.totalSeats.toNat ∧
    roster.totalSeats.toNat ≤ 10) &&
  ((List.finRange 10).all fun i => (List.finRange 10).all fun j =>
    decide (i.val < j.val → j.val < roster.totalSeats.toNat → roster.rk i ≠ roster.rk j)) &&
  decide (c.mask.toNat < 2 ^ roster.totalSeats.toNat ∧
    roster.threshold.toNat ≤ popcountBits c.mask 10) &&
  ((List.finRange 10).all fun i =>
    if c.mask.getLsbD i.val then
      let seatPk := arrBytes mem (seat i) 1312
      decide (i.val < roster.totalSeats.toNat) &&
      decide (receiptKeyHash P seatPk = roster.rk i) &&
      verifyBytes seatPk (formatted (strBytes "DRGTOPRF/ISSUED/v4")
        (dgBytes (receiptMsg P top key c.mask pk c.digest))) (c.signature i)
    else true)

variable {c : Receipts} {P : Permutation} {mem : Heap} {roster : ReceiptRosterVal}
  {top key : D50} {pk : List UInt8} {seat : Fin 10 → Word}

theorem Receipts.valid_of_verify (ok : c.verify P mem roster top key pk seat = true) :
    c.Valid P mem roster top key pk seat := by
  simp only [Receipts.verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at ok
  obtain ⟨⟨⟨⟨lo, le, hi⟩, unique⟩, bound, threshold⟩, replies⟩ := ok
  refine ⟨lo, le, hi, unique, bound, threshold, ?_⟩
  intro i hit
  have selected := replies i
  simp only [hit, ↓reduceIte] at selected
  simp only [Bool.and_eq_true, decide_eq_true_eq, verifyBytes_iff] at selected
  exact ⟨selected.1.1, selected.1.2, selected.2⟩

/-- Verification and the exact arena opening together give the existing
global validator its quorum. Matching alone does not check signatures. -/
theorem Receipts.global_of_verify (opened : c.matches mem seat = true)
    (ok : c.verify P mem roster top key pk seat = true) :
    GlobalCertOk P mem roster top key pk :=
  Receipts.toGlobal opened (Receipts.valid_of_verify ok)

#guard !verifyBytes [] [] []
#guard !verifyBytes (List.replicate 1312 0) [] [0]

#assert_std_axioms verifyBytes_iff Receipts.valid_of_verify Receipts.global_of_verify
end PanZk.Zkvm.SolanaSquared.DirectoryEditChild.RegistrationInput
