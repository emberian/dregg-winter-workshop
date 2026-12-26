-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.ReceiverMemory
import Std.Data.HashMap.Lemmas

/-! Check each old word against the latest committed word for its address.
The same pass consumes the public final reads. A register-only invocation
can check equality of its windows directly, without constructing any cells. -/
namespace SolanaLift.Cfg.Receiver
open Dsig.Piop.MemTwist
set_option autoImplicit false

private instance : DecidableRel beforeWindow := fun a b => by
  unfold beforeWindow
  infer_instance

private instance (accounts : Array Codec.Account) (op : UInt64 × UInt64 × UInt64) :
    Decidable (cellOK accounts op) := by
  unfold cellOK
  dsimp only
  infer_instance

private abbrev Cache := Std.HashMap Nat (BitVec 64)

private def checkReads (m : Nat → BitVec 64) : Cache → List (TOp Nat 64) → Bool
  | _, [] => true
  | c, o :: rest =>
    o.rd == c.getD o.key (m o.key) && checkReads m (c.insert o.key o.wr) rest

private theorem checkReads_sound (m : Nat → BitVec 64) (c : Cache) (pre rest : List (TOp Nat 64))
    (hc : ∀ k, c.getD k (m k) = val m pre k) (h : checkReads m c rest = true) :
    Reads m pre rest := by
  induction rest generalizing c pre with
  | nil => trivial
  | cons o rest ih =>
    rw [checkReads, Bool.and_eq_true, beq_iff_eq] at h
    have rd := h.1.trans (hc o.key)
    refine ⟨rd, ih _ _ ?_ h.2⟩
    intro k
    simp only [Std.HashMap.getD_insert, val_snoc, hc, beq_iff_eq]
    split
    · rename_i he
      subst k
      rw [← rd, TOp.inc, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · rfl

def checkMemory (accounts : Array Codec.Account) (ops : Tape) : Bool :=
  decide (accounts.toList.Pairwise beforeWindow) &&
  decide (∀ a ∈ accounts.toList, 0x400000000 ≤ a.va.toNat ∧ a.va.toNat < 0x500000000 ∧
    a.va.toNat + a.before.size ≤ 0x500000000) &&
  match ops with
  | [] => decide (∀ a ∈ accounts.toList, a.after = a.before)
  | _ :: _ =>
    decide (∀ a ∈ accounts.toList, a.after.size = a.before.size ∧
      (a.writable = false → a.after = a.before)) &&
    decide (∀ op ∈ ops, cellOK accounts op) &&
    checkReads (initial accounts) ∅ (twist ops ++
      (imageKeys accounts).map (probe (imageWord accounts true)))

theorem checkMemory_sound {accounts : Array Codec.Account} {ops : Tape}
    (h : checkMemory accounts ops = true) : MemoryOK accounts ops := by
  unfold checkMemory at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨ho, bounds⟩, ok⟩ := h
  cases ops with
  | nil => exact MemoryOK.unchanged ho bounds (of_decide_eq_true ok)
  | cons o rest =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    refine ⟨ho, ?_, ok.1.2, checkReads_sound _ _ _ _ ?_ ok.2⟩
    · intro a ha
      obtain ⟨lo, hi, fit⟩ := bounds a ha
      exact ⟨lo, hi, fit, ok.1.1 a ha⟩
    · intro k
      rw [Std.HashMap.getD_empty, val_nil]

#assert_std_axioms checkMemory_sound
end SolanaLift.Cfg.Receiver
