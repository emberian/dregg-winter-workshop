import Dsig.CallTree.Authorization
import Dsig.CallTree.PublicDecision
import Dsig.Tactics.StdAxioms

/-! # The call tree's compiled public clauses are `Authorized`'s

Each export of `Dsig.CallTree.PublicDecision` that `dsig-calltree` links is the clause of
`Dsig.CallTree.Authorization` it decides, for every input:

* `idByte8_iff`, `idLen64_iff`, `validId_iff`: an identifier is `validId` exactly when its length
  passes `idLen64` and every byte passes `idByte8`, which is how the Rust applies them.
* `amount64_toNat`: the linked amount is the `min` `synth` puts in the action.
* `capOk64_iff`: the linked cap check is `accepts_iff`'s bound, `zkPolicyCapBound`. -/

namespace Dsig.CallTree.PublicDecisionSound

open Dsig.CallTree.Authorization Dsig.CallTree.PublicDecision

set_option autoImplicit false

/-- `idByte8` is the byte condition of `validId`. -/
theorem idByte8_iff (b : UInt8) :
    idByte8 b = true ↔
      (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨
        (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨ b.toNat = 95 := by
  simp only [idByte8, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt8.le_iff_toNat_le]
  constructor
  · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h)
    · exact .inl ⟨h1, h2⟩
    · exact .inr (.inl ⟨h1, h2⟩)
    · exact .inr (.inr (.inl ⟨h1, h2⟩))
    · exact .inr (.inr (.inr (by rw [h]; rfl)))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h)
    · exact .inl (.inl (.inl ⟨h1, h2⟩))
    · exact .inl (.inl (.inr ⟨h1, h2⟩))
    · exact .inl (.inr ⟨h1, h2⟩)
    · exact .inr (UInt8.toNat_inj.mp (by rw [h]; rfl))

/-- `idLen64` on a length that fits a word is `validId`'s length condition. -/
theorem idLen64_iff (n : Nat) (h : n < 2 ^ 64) :
    idLen64 (UInt64.ofNat n) = true ↔ 0 < n ∧ n ≤ 64 := by
  have e : (UInt64.ofNat n).toNat = n := by simp [Nat.mod_eq_of_lt h]
  simp only [idLen64, Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, e]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by simpa using a, by simpa using b⟩

/-- **The linked identifier check is `validId`.** -/
theorem validId_iff (bs : List UInt8) (h : bs.length < 2 ^ 64) :
    validId bs ↔ idLen64 (UInt64.ofNat bs.length) = true ∧ ∀ b ∈ bs, idByte8 b = true := by
  rw [idLen64_iff _ h]
  simp only [validId, idByte8_iff]
  exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

/-- **The linked amount is `synth`'s.** For a cap that fits a word, `amount64` is the `min` the
synthesized action carries. -/
theorem amount64_toNat (amount : BitVec 64) (cap : UInt64) :
    (amount64 (UInt64.ofBitVec amount) cap).toNat = min amount.toNat cap.toNat := by
  have e : (UInt64.ofBitVec amount).toNat = amount.toNat := rfl
  unfold amount64
  by_cases h : UInt64.ofBitVec amount ≤ cap
  · have h' : amount.toNat ≤ cap.toNat := e ▸ UInt64.le_iff_toNat_le.mp h
    rw [show min (UInt64.ofBitVec amount) cap = UInt64.ofBitVec amount from ite_eq_left h, e,
      Nat.min_eq_left h']
  · have h' : cap.toNat ≤ amount.toNat := by
      have := mt UInt64.le_iff_toNat_le.mpr h
      omega
    rw [show min (UInt64.ofBitVec amount) cap = cap from ite_eq_right h, Nat.min_eq_right h']

theorem synth_amount (kind : ActionKind) (f : Fields) (cap : UInt64) :
    (synth kind f cap.toNat).amount.toNat = (amount64 (UInt64.ofBitVec f.amount) cap).toNat := by
  rw [amount64_toNat]
  have : min f.amount.toNat cap.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) f.amount.isLt
  simp [synth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]

/-- **The linked cap check is the policy automaton's bound.** -/
theorem capOk64_iff (cap : UInt64) : capOk64 cap = true ↔ cap.toNat < zkPolicyCapBound := by
  simp [capOk64, UInt64.lt_iff_toNat_lt, zkPolicyCapBound]

end Dsig.CallTree.PublicDecisionSound

#assert_std_axioms
  Dsig.CallTree.PublicDecisionSound.idByte8_iff
  Dsig.CallTree.PublicDecisionSound.idLen64_iff
  Dsig.CallTree.PublicDecisionSound.validId_iff
  Dsig.CallTree.PublicDecisionSound.amount64_toNat
  Dsig.CallTree.PublicDecisionSound.synth_amount
  Dsig.CallTree.PublicDecisionSound.capOk64_iff
