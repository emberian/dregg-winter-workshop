-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.WitnessedCall.RecordChunk
import PanZk.Zkvm.SemBookFactsCache

/-! # When the decrypted response and its signed tree use the same records

Opening a record fixes its header, ciphertext and tag (`recordAt_det`).
* `appStream_headers`: every record opened by `appStream` starts with TLS 1.3 `[23, 3, 3]`,
  so its header word is nonzero.
* `opened_prefix_of_signed`: given both record layouts, successful decryption and the
  zero sentinel after the signed tree, `opened` is a prefix of
  `signed` (`opened.length ≤ signed.length ∧ signed.take opened.length = opened`), ending
  at the server's authenticated `close_notify`.
* `same_records`: when `RecordBook`'s advice `close_notify` position is also known, the tree's
  ban on early closes strengthens the prefix to exact equality `opened = signed`.
-/
namespace PanZk.Zkvm.SolanaSquared.PublicHttps
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall (Bytes ByteRange leNat leBytes slice appStream realPrimitives)
open PanZk.WitnessedCall.RecordBook
set_option autoImplicit false

def recordsEnd : BitVec 64 → List Bytes → BitVec 64
  | p, [] => p
  | p, r :: rest => recordsEnd (nextRec p r) rest

theorem recordsEnd_append (p : BitVec 64) (a b : List Bytes) :
    recordsEnd p (a ++ b) = recordsEnd (recordsEnd p a) b := by
  induction a generalizing p with
  | nil => rfl
  | cons r rs ih => simp [recordsEnd, ih]

/-- Every record accepted by `appStream` has TLS 1.3 application-data record prefix `[23, 3, 3]`. -/
theorem appStream_take3 {P : PanZk.WitnessedCall.Primitives} {closed : Bool} :
    ∀ {s : Bytes} {seq : Nat} {recs : List Bytes} {out : Bytes},
      appStream P closed s seq recs = some out →
      ∀ r ∈ recs, r.take 3 = [23, 3, 3]
  | _, _, [], _, _, _, hr => nomatch hr
  | s, seq, rec :: rest, out, h, r, hr => by
    unfold appStream at h
    dsimp only at h
    split at h
    · rename_i hcond
      rcases List.mem_cons.1 hr with rfl | hr'
      · exact hcond.1
      · split at h
        · rename_i content hmatch
          cases hs : appStream P closed s (seq + 1) rest with
          | none => simp [hs] at h
          | some tail => exact appStream_take3 hs r hr'
        · rename_i x hmatch
          split at h
          · exact appStream_take3 h r hr'
          · cases h
        · rename_i l2 l1 l0 body hmatch
          split at h
          · exact appStream_take3 h r hr'
          · cases h
        · split at h
          · rename_i hnil; subst hnil; cases hr'
          · cases h
        · cases h
    · cases h

/-- A `RecordAt` record whose first three bytes are `[23, 3, 3]` has a nonzero `hdrWord`. -/
theorem hdrWord_ne_zero_of_take3 {rec : Bytes} (hlen : 21 < rec.length) (hbr : ByteRange rec)
    (h23 : rec.take 3 = [23, 3, 3]) : hdrWord rec ≠ 0#64 := by
  intro hz
  have h0 : (hdrWord rec).toNat % 256 = 0 := by rw [hz]; rfl
  rcases rec with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩
  all_goals try (simp at hlen)
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at h23
  obtain ⟨rfl, rfl, rfl, _⟩ := h23
  have hb3 : b3 < 256 := hbr b3 (by simp)
  have hb4 : b4 < 256 := hbr b4 (by simp)
  have hlt : leNat [23, 3, 3, b3, b4] < 2 ^ 64 := by
    simp only [leNat, List.foldr_cons, List.foldr_nil]; omega
  unfold hdrWord at h0
  simp only [List.take_succ_cons, List.take_zero] at h0
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h0
  simp only [leNat, List.foldr_cons, List.foldr_nil] at h0
  omega

/-- Every record in `RecordsAt mem p recs` opened by `appStream` has `hdrWord r ≠ 0#64`. -/
theorem appStream_headers {mem : Heap} {p : BitVec 64} {closed : Bool}
    {s : Bytes} {seq : Nat} {recs : List Bytes} {out : Bytes}
    (hr : RecordsAt mem p recs) (ha : appStream realPrimitives closed s seq recs = some out) :
    ∀ r ∈ recs, hdrWord r ≠ 0#64 := by
  have h3 := appStream_take3 ha
  have hrec : ∀ {q : BitVec 64} {ls : List Bytes}, RecordsAt mem q ls →
      ∀ r ∈ ls, 21 < r.length ∧ ByteRange r := by
    intro q ls hls
    induction ls generalizing q with
    | nil => intro _ hm; exact nomatch hm
    | cons x xs ih =>
      intro r hm
      rcases List.mem_cons.1 hm with rfl | hm'
      · exact ⟨hls.1.1, hls.1.2.2.1⟩
      · exact ih hls.2 r hm'
  intro r hm
  obtain ⟨hl, hb⟩ := hrec hr r hm
  exact hdrWord_ne_zero_of_take3 hl hb (h3 r hm)

/-- `RecordAt` uniquely determines the record bytes from `(mem, p)`. -/
theorem recordAt_det {mem : Heap} {p : BitVec 64} {r₁ r₂ : Bytes}
    (h1 : RecordAt mem p r₁) (h2 : RecordAt mem p r₂) : r₁ = r₂ := by
  have hm := h1.2.2.2.1.symm.trans h2.2.2.2.1
  have hhdr : hdrWord r₁ = hdrWord r₂ := congrArg Prod.fst hm
  have hctW : BitVec.ofNat 64 (ctLenOf r₁) = BitVec.ofNat 64 (ctLenOf r₂) := congrArg Prod.snd hm
  have hct : ctLenOf r₁ = ctLenOf r₂ := by
    have := congrArg BitVec.toNat hctW
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := h1.2.1; omega),
      Nat.mod_eq_of_lt (by have := h2.2.1; omega)] at this
    exact this
  have hlen : r₁.length = r₂.length := by unfold ctLenOf at hct; have := h1.1; have := h2.1; omega
  have hctPad : ctPadded r₁ = ctPadded r₂ := by
    have hs1 := h1.2.2.2.2.1
    have hs2 := h2.2.2.2.2.1
    rw [hct] at hs1
    exact hs1.symm.trans hs2
  have htag : r₁.drop (r₁.length - 16) = r₂.drop (r₂.length - 16) := by
    have ht1 := h1.2.2.2.2.2
    have ht2 := h2.2.2.2.2.2
    rw [hct] at ht1
    exact ht1.symm.trans ht2
  have htake5 : r₁.take 5 = r₂.take 5 := by
    have unpack : ∀ r : Bytes, 21 < r.length → ByteRange r →
        leBytes 5 (hdrWord r).toNat = r.take 5 := by
      intro r hr hb
      have len : (r.take 5).length = 5 := by rw [List.length_take]; omega
      have br : ByteRange (r.take 5) := fun b h => hb b (List.mem_of_mem_take h)
      have lt : leNat (r.take 5) < 2 ^ 64 := leNat_lt_of_len _ br 8 (by omega)
      rw [hdrWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
      simpa only [len] using leBytes_leNat (r.take 5) br
    rw [← unpack r₁ h1.1 h1.2.2.1, ← unpack r₂ h2.1 h2.2.2.1, hhdr]
  have unpad : ∀ r : Bytes, (ctPadded r).take (ctLenOf r) = slice r 5 (ctLenOf r) := by
    intro r
    have hl : (slice r 5 (ctLenOf r)).length = ctLenOf r := by
      rw [slice, List.length_take, List.length_drop, ctLenOf]; omega
    unfold ctPadded
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hctSlice : slice r₁ 5 (ctLenOf r₁) = slice r₂ 5 (ctLenOf r₂) := by
    rw [← unpad, ← unpad, hctPad, hct]
  have decomp (r : Bytes) (hr : 21 < r.length) :
      r.take 5 ++ slice r 5 (ctLenOf r) ++ r.drop (r.length - 16) = r := by
    have tail : (r.drop 5).drop (ctLenOf r) = r.drop (r.length - 16) := by
      rw [List.drop_drop, ctLenOf, show 5 + (r.length - 21) = r.length - 16 by omega]
    rw [List.append_assoc, ← tail, slice, List.take_append_drop, List.take_append_drop]
  exact (decomp r₁ h1.1).symm.trans (by rw [htake5, hctSlice, htag]; exact decomp r₂ h2.1)

theorem records_prefix {mem : Heap} {p : BitVec 64} {a b : List Bytes}
    (ha : RecordsAt mem p a) (hb : RecordsAt mem p b) (le : a.length ≤ b.length) :
    b.take a.length = a ∧ RecordsAt mem (recordsEnd p a) (b.drop a.length) := by
  induction a generalizing p b with
  | nil => exact ⟨rfl, hb⟩
  | cons x xs ih =>
    cases b with
    | nil => simp at le
    | cons y ys =>
      have eq := recordAt_det ha.1 hb.1
      subst y
      obtain ⟨h, t⟩ := ih ha.2 hb.2 (by simpa using le)
      exact ⟨by simp [h], t⟩

/-- Prefix agreement without a close-position hypothesis: if `opened` decrypts cleanly
under `appStream` (ending at the server's `close_notify`) and `(mem (recordsEnd p signed)).1 = 0#64`,
then `opened` is a prefix of the signed record list `signed`. -/
theorem opened_prefix_of_signed {mem : Heap} {p : BitVec 64} {s out : Bytes}
    {opened signed : List Bytes}
    (ho : RecordsAt mem p opened) (hs : RecordsAt mem p signed)
    (ha : appStream realPrimitives true s 0 opened = some out)
    (sentinel : (mem (recordsEnd p signed)).1 = 0#64) :
    opened.length ≤ signed.length ∧ signed.take opened.length = opened := by
  have headers := appStream_headers ho ha
  by_cases le : opened.length ≤ signed.length
  · exact ⟨le, (records_prefix ho hs le).1⟩
  · exfalso
    obtain ⟨_, rest⟩ := records_prefix hs ho (by omega)
    cases eq : opened.drop signed.length with
    | nil =>
      have := congrArg List.length eq
      simp only [List.length_drop, List.length_nil] at this
      omega
    | cons r rs =>
      rw [eq] at rest
      have hr : r ∈ opened := List.mem_of_mem_drop (show r ∈ opened.drop signed.length by rw [eq]; exact List.mem_cons_self ..)
      rw [rest.1.2.2.2.1] at sentinel
      exact headers r hr sentinel

theorem same_records {mem : Heap} {p advice : BitVec 64} {opened signed : List Bytes}
    (ho : RecordsAt mem p opened) (hs : RecordsAt mem p signed)
    (headers : ∀ r ∈ opened, hdrWord r ≠ 0#64)
    (sentinel : (mem (recordsEnd p signed)).1 = 0#64)
    (closed : ∃ i : Nat, opened.length = i + 1 ∧
      (mem (advice + BitVec.ofNat 64 (6 * i))).2 = 21#64)
    (early : ∀ i : Nat, i + 1 < signed.length →
      (mem (advice + BitVec.ofNat 64 (6 * i))).2 ≠ 21#64) :
    opened = signed := by
  obtain ⟨i, hi, hclose⟩ := closed
  have le : signed.length ≤ opened.length :=
    Nat.le_of_not_lt fun lt => early i (by omega) hclose
  obtain ⟨h, rest⟩ := records_prefix hs ho le
  cases eq : opened.drop signed.length with
  | nil =>
    have e := List.take_append_drop signed.length opened
    rw [h, eq, List.append_nil] at e
    exact e.symm
  | cons r rs =>
    rw [eq] at rest
    have hr : r ∈ opened := List.mem_of_mem_drop (show r ∈ opened.drop signed.length by rw [eq]; exact List.mem_cons_self ..)
    rw [rest.1.2.2.2.1] at sentinel
    exact False.elim (headers r hr sentinel)

#assert_std_axioms appStream_headers recordAt_det opened_prefix_of_signed same_records
end PanZk.Zkvm.SolanaSquared.PublicHttps
