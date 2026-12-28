-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.RecordContracts
import Dsig.Tactics.StdAxioms

/-! # Size of a stream opened from protected records

Each record layout bounds its ciphertext. Removing the tag, padding and
content type cannot increase length. A post-handshake message or close
contributes no application bytes. This bound works in both directions.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps

open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall (Bytes appStream realPrimitives innerSplit aeadOpen chacha20Xor)
open PanZk.WitnessedCall.RecordBook (RecordsAt RecordAt ctLenOf)
set_option autoImplicit false

private theorem opened_size {key nonce aad sealed inner : Bytes}
    (h : aeadOpen key nonce aad sealed = some inner) :
    inner.length ≤ sealed.length - 16 := by
  unfold aeadOpen at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
      simp only [chacha20Xor, List.length_map, List.length_zip, List.length_take]
      omega
    · cases h

private theorem unpad_size (bs : Bytes) :
    (bs.dropWhile (· == 0)).length ≤ bs.length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [List.dropWhile_cons]
    split
    · exact Nat.le.step ih
    · exact Nat.le_refl _

private theorem content_size {m : Heap} {p : BitVec 64}
    {key nonce rec content : Bytes} (lay : RecordAt m p rec)
    (h : (aeadOpen key nonce (rec.take 5) (rec.drop 5) >>= innerSplit) = some (content, 23)) :
    content.length ≤ 65536 := by
  cases hdec : aeadOpen key nonce (rec.take 5) (rec.drop 5) with
  | none => rw [hdec] at h; cases h
  | some inner =>
    rw [hdec] at h
    change innerSplit inner = some (content, 23) at h
    have hl := opened_size hdec
    have hp := unpad_size inner.reverse
    have hc := lay.2.1
    unfold ctLenOf at hc
    unfold innerSplit at h
    split at h
    · cases h
    · rename_i t rev hr
      rw [hr] at hp
      cases h
      simp only [List.length_cons, List.length_reverse, List.length_drop] at hl hp ⊢
      omega

/-- A common bound for the HTTP and JSON readers. No assumption about
the declared size of an HTTP body is needed. -/
theorem appStream_length_le {m : Heap} {p : BitVec 64} {closed : Bool}
    {s : Bytes} {seq : Nat} {records : List Bytes} {plain : Bytes}
    (ho : RecordsAt m p records)
    (ha : appStream realPrimitives closed s seq records = some plain) :
    plain.length ≤ records.length * 65536 := by
  induction records generalizing p s seq plain with
  | nil =>
    cases closed <;> simp [appStream] at ha
    subst plain
    exact Nat.le_refl _
  | cons rec rest ih =>
    obtain ⟨lay, tail⟩ := ho
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    unfold appStream at ha
    dsimp only at ha
    split at ha
    · split at ha
      · rename_i content hmatch
        have limit := content_size lay hmatch
        cases next : appStream realPrimitives closed s (seq + 1) rest with
        | none => rw [next] at ha; cases ha
        | some out =>
          have bound := ih tail next
          rw [next] at ha
          change some (content ++ out) = some plain at ha
          cases ha
          rw [List.length_append]
          omega
      · split at ha
        · exact Nat.le_trans (ih tail ha) (Nat.le_add_right ..)
        · cases ha
      · split at ha
        · exact Nat.le_trans (ih tail ha) (Nat.le_add_right ..)
        · cases ha
      · split at ha
        · cases ha
          exact Nat.zero_le _
        · cases ha
      · cases ha
    · cases ha

#assert_std_axioms appStream_length_le
end PanZk.Zkvm.SolanaSquared.PublicHttps
