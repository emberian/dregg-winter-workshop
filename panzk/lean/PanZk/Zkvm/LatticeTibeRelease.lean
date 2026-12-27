-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.LatticeTibeMempool
import PanZk.Zkvm.SlotRecovery

/-! # Quorum-gated signing and threshold key sets as opening keys -/

namespace PanZk.Zkvm.LatticeTibeMempool
open PanZk.Zkvm.SignsOnce (Record One one_nil Ev run Kept)
open PanZk.Zkvm.Samasika.Finality (Table)
open PanZk.Zkvm.SlotEncryption (Cipher)
open PanZk.Zkvm

set_option autoImplicit false

abbrev VoteLog := (Nat × Nat) → Nat → Nat → Bool

/-- Weigh the votes for this exact batch at this slot. -/
def lockCheck (T : Table Nat) (votes : VoteLog) (m : SyndromeLock) : Bool :=
  decide (2 * T.total < 3 * T.signed (votes m.slot m.batchId))

theorem stakeLocked_of_check {T : Table Nat} {votes : VoteLog} {m : SyndromeLock}
    (pass : lockCheck T votes m = true) : StakeLocked T votes m.epoch m.seq m.batchId :=
  by
    change 2 * T.total < 3 * T.signed (votes m.slot m.batchId)
    exact of_decide_eq_true pass

/-- An interrupted write persists but sends nothing. Requests without
a quorum never reach the durable signer. -/
def gated (T : Table Nat) (votes : VoteLog) (requests : List (SyndromeLock × Bool)) :
    List (Ev (Nat × Nat) SyndromeLock) :=
  (requests.filter fun p => lockCheck T votes p.1).map fun p =>
    if p.2 then .cut p.1 else .ask p.1

theorem gated_kept (T : Table Nat) (votes : VoteLog) (requests : List (SyndromeLock × Bool)) :
    Kept (gated T votes requests) := by
  intro e he record
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
  split <;> simp

private theorem asked_of_emitted {m : SyndromeLock} :
    ∀ (r : Record (Nat × Nat) SyndromeLock) (es : List (Ev (Nat × Nat) SyndromeLock)),
      m ∈ (run SyndromeLock.slot r es).2 → Ev.ask m ∈ es
  | _, [], h => (List.not_mem_nil h).elim
  | r, e :: es, h => by
    rw [run] at h
    rcases List.mem_append.mp h with head | tail
    · cases e with
      | ask x =>
        simp only [SignsOnce.step] at head
        split at head
        · obtain rfl := List.mem_singleton.mp head; exact List.mem_cons_self
        · exact (List.not_mem_nil head).elim
      | cut | back => exact (List.not_mem_nil head).elim
    · exact List.mem_cons_of_mem _ (asked_of_emitted _ _ tail)

/-- The emitted list is the signer's actual output, including rejections
of conflicting requests and cuts between writing and sending. -/
theorem gated_rule (T : Table Nat) (off : Nat → Bool) (votes : VoteLog)
    (requests : Nat → List (SyndromeLock × Bool)) :
    PostLockTibeRule T off votes (fun _ => []) (fun i => gated T votes (requests i))
      (fun i m => m ∈ (run SyndromeLock.slot [] (gated T votes (requests i))).2) := by
  refine ⟨fun _ _ _ => one_nil, fun i _ _ => gated_kept T votes (requests i),
    fun _ _ _ _ h => h, ?_⟩
  intro i m _ _ emitted
  obtain ⟨⟨x, cut⟩, mem, eq⟩ := List.mem_map.mp (asked_of_emitted _ _ emitted)
  have check : lockCheck T votes x = true := (List.mem_filter.mp mem).2
  cases cut <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Ev.ask.injEq] at eq
  · subst x
    exact stakeLocked_of_check check

namespace TibeFoCipher

/-- One opening key contains a complete threshold set. Checking the
length as well as validity is essential for the decoder's contract. -/
def ofSlot {T M C R : Type} [DecidableEq C] (s : Cipher T M C R) : TibeFoCipher T M C (List R) where
  encrypt := s.encrypt
  read := s.read
  decaps := s.tapeOf
  keyValid ks := decide (ks.length = s.t) && s.valid ks

theorem ofSlot_correct {T M C R : Type} [DecidableEq C] {s : Cipher T M C R}
    (dec : SlotEncryption.Recovers s) (read : SlotEncryption.Reads s) :
    (ofSlot s).Recovers ∧ (ofSlot s).Reads := by
  refine ⟨fun ks seed m ok => ?_, read⟩
  obtain ⟨size, good⟩ := Bool.and_eq_true_iff.mp ok
  exact dec ks seed m (of_decide_eq_true size) good

open SlotEncryption.Packed in
/-- A concrete instance at the field-symbol layer of the packed slot
cipher. No assumption about the correctness of opening a ciphertext. -/
theorem packed_correct {F : Type} [Dsig.Piop.LawfulField F] [DecidableEq F] {n t : Nat}
    (L : Layout F n t) (key : Nat → F) (pad : Tape F t → F) :
    (ofSlot (cipher L key pad)).Recovers ∧ (ofSlot (cipher L key pad)).Reads :=
  ofSlot_correct (cipher_recovers L key pad) (cipher_reads L key pad)

end TibeFoCipher

#assert_std_axioms stakeLocked_of_check gated_kept asked_of_emitted gated_rule
  TibeFoCipher.ofSlot_correct TibeFoCipher.packed_correct
end PanZk.Zkvm.LatticeTibeMempool
