-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonAtPath

/-! # The exact JSON text checked by the directory

The 66-byte challenge is already the strict serialization of the
expected string. There is no separate hypothesis about how to parse
the value recovered from its nine packed words.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SolanaSquared.Book (D50)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (dgBytes)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested
open PanZk.WitnessedCall (Bytes PathSeg JVal esc escByte jsonLex ser readJson jsonLex_ser
  readJson_ser responseView)

set_option autoImplicit false
set_option maxRecDepth 4096

private theorem escape_digit (d : Nat) :
    escByte (hexDigit d) = [hexDigit d] := by
  have ok : (48 ≤ hexDigit d ∧ hexDigit d ≤ 57) ∨ 97 ≤ hexDigit d := by
    unfold hexDigit; split <;> omega
  unfold escByte
  repeat' first | rfl | split | omega

private theorem escape_hex (xs : List UInt8) : esc (hexBytes xs) = hexBytes xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change esc (hexDigit (x.toNat / 16) :: hexDigit (x.toNat % 16) :: hexBytes xs) = _
    rw [PanZk.WitnessedCall.esc_cons, PanZk.WitnessedCall.esc_cons, escape_digit, escape_digit, ih]
    rfl

theorem challenge_serialized (stmt : D50) :
    challengeRaw stmt = ser (.str (hexBytes (dgBytes (challengeDigest stmt)))) := by
  rw [ser, escape_hex]; rfl

theorem read_challenge (stmt : D50) :
    readJson (challengeRaw stmt) = some (.str (hexBytes (dgBytes (challengeDigest stmt)))) := by
  rw [challenge_serialized]
  exact readJson_ser _ True.intro

/-- Reduce the remaining directory interpretation to the document
and its actual first-key lookup, with no parser premise for the value. -/
theorem strict_challenge_iff (stmt : D50) (body key : Bytes) :
    strictReading.value body [.key key] (challengeRaw stmt) ↔
      ∃ doc : JVal, responseView .json body = some doc ∧
        doc.at? [.key key] = some (.str (hexBytes (dgBytes (challengeDigest stmt)))) := by
  constructor
  · rintro ⟨doc, v, whole, field, piece⟩
    rw [read_challenge, Option.some.injEq] at piece
    exact ⟨doc, whole, by rw [field, ← piece]⟩
  · rintro ⟨doc, whole, field⟩
    exact ⟨doc, _, whole, field, read_challenge stmt⟩

#assert_std_axioms challenge_serialized read_challenge strict_challenge_iff
#print axioms read_challenge
#print axioms strict_challenge_iff

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
