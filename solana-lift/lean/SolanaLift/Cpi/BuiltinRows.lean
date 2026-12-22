-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Callee
import SolanaLift.PartialConservation

/-!
# A satisfied conservation step answers for an invoked System transfer

`partialConservationStep` states the rules and effects of the built-in programs' instructions in its own
port words. `SystemPorts` says which words of an invoked System instruction those are: the callee's
accounts as the transaction holds them and its data. `systemStep_transfer` turns a satisfied step into the
transfer the runtime executes (`SystemTransfer`), and `systemStep_discharged` into the callee a caller's
join needs: no run of anything, and the balances after are the step's own words.
-/

namespace SolanaLift.Cpi
open Svm SolanaLift.Refine SolanaLift.PartialConservation
open Trjitt.Sbpf (readU64LE)

set_option autoImplicit false

/-- The port words of a System transfer are the instruction's and its two accounts'. -/
structure SystemPorts (t : TxnCtx) (instr : InstrInfo) (w : Nat → BitVec 64) (k₀ k₁ : Pubkey) (a₀ a₁ : Account) :
    Prop where
  kind : w kindW = 0#64
  dec : System.decode instr.data = some (.transfer (w amountW).toNat)
  count : instr.accounts.size = 2
  prog : t.programKey? instr = some Pubkey.systemProgram
  native : ∃ p, t.accounts[instr.programIdx]? = some p ∧ p.owner = Pubkey.nativeLoader
  w₀ : (instr.accounts.getD 0 default).isWritable = true
  w₁ : (instr.accounts.getD 1 default).isWritable = true
  acc₀ : t.accounts[idxOf instr 0]? = some a₀
  acc₁ : t.accounts[idxOf instr 1]? = some a₁
  key₀ : t.keys[idxOf instr 0]? = some k₀
  key₁ : t.keys[idxOf instr 1]? = some k₁
  srcKey : ∀ i, i < 4 → readU64LE k₀.bytes (8 * i) = U (w (srcKeyW + i))
  dstKey : ∀ i, i < 4 → readU64LE k₁.bytes (8 * i) = U (w (dstKeyW + i))
  owner : ∀ i, i < 4 → readU64LE a₀.owner.bytes (8 * i) = U (w (srcProgW + i))
  lam₀ : a₀.lamports = (w srcLampPreW).toNat
  lam₁ : a₁.lamports = (w dstLampPreW).toNat
  dataLen : a₀.data.size = (w dataLenW).toNat
  /-- The step's authority signs the callee's instruction. -/
  signs : (∀ i, i < 4 → w (authW + i) = w (srcKeyW + i)) → (instr.accounts.getD 0 default).isSigner = true
  /-- The two accounts are two. -/
  other : w selfW = 0#64

theorem is4_at {w c : Nat → BitVec 64} {a : Nat} (h : Is4 w a c) (i : Nat) (hi : i < 4) : w (a + i) = c i := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> assumption

theorem systemStep_transfer {t : TxnCtx} {instr : InstrInfo} {w : Nat → BitVec 64} {k₀ k₁ : Pubkey} {a₀ a₁ : Account}
    (p : SystemPorts t instr w k₀ k₁ a₀ a₁) (sat : partialConservationStep.Sat w) :
    SystemTransfer t instr (w amountW).toNat a₀ a₁ ∧
      (w srcLampPostW).toNat = a₀.lamports - (w amountW).toNat ∧
      (w dstLampPostW).toNat = a₁.lamports + (w amountW).toNat := by
  have S := partialConservationRows_sound sat
  have self : w selfW ≠ 1#64 := by rw [p.other]; decide
  have out : lampOut w = (w amountW).toNat := by simp [lampOut, PartialConservation.moved, p.kind, p.other]
  have plainFee : (w feeW).toNat = 0 := by
    have b : w bpsW = 0#64 := S.rate.2 (S.bits.1.resolve_right fun o => by
      rcases S.modes.1 o with c | c <;> exact absurd (p.kind.symm.trans c) (by decide))
    rw [S.fee, b]; simp [transferFee]
  have net : (w netW).toNat = (w amountW).toNat := by have := S.split; omega
  have inn : lampIn w = (w amountW).toNat := by
    simp [lampIn, PartialConservation.moved, p.kind, p.other, net]
  have debit := S.srcLamports
  have credit := S.dstLamports
  rw [out] at debit
  rw [inn] at credit
  have post := (w dstLampPostW).isLt
  have owned : a₀.owner = Pubkey.systemProgram := by
    apply pubkey_of_words
    intro i hi
    rw [p.owner i hi, is4_at (S.program.2.1 (.inl p.kind)) i hi]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
  refine ⟨{ dec := p.dec, count := p.count, prog := p.prog, native := p.native, w₀ := p.w₀, w₁ := p.w₁,
            acc₀ := p.acc₀, acc₁ := p.acc₁, owned, signer := p.signs (is4_at (S.authority.1 (.inl p.kind))),
            ne := ?_, empty := ?_, fits := ?_, funds := ?_ }, ?_, ?_⟩
  · intro e
    apply self
    refine S.self.mpr ?_
    have hk : k₀ = k₁ := by
      have := p.key₀
      rw [e, p.key₁] at this
      exact (Option.some.inj this).symm
    have same : ∀ i, i < 4 → w (srcKeyW + i) = w (dstKeyW + i) := by
      intro i hi
      have h := (p.srcKey i hi).symm.trans (hk ▸ p.dstKey i hi)
      exact congrArg UInt64.toBitVec h
    exact ⟨same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide)⟩
  · rw [p.dataLen, S.plain p.kind]; rfl
  · rw [p.lam₁]; omega
  · rw [p.lam₀]; omega
  · rw [p.lam₀]; omega
  · rw [p.lam₁]; omega

/-- **A callee proved by the conservation circuit**: the runtime's execution of the invoked System transfer,
with the balances the step states and nothing run. -/
theorem systemStep_discharged {t t₁ : TxnCtx} {instr : InstrInfo} {w : Nat → BitVec 64} {k₀ k₁ : Pubkey}
    {a₀ a₁ : Account} (p : SystemPorts t instr w k₀ k₁ a₀ a₁) (sat : partialConservationStep.Sat w)
    (env : ExecEnv) (free : Nat) {cu : Nat} (hcu : System.computeUnits ≤ cu) (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    Discharged env free ⟨t, instr, cu,
      ⟨Cpi.moved t instr a₀ a₁ (w srcLampPostW).toNat (w dstLampPostW).toNat, cu - System.computeUnits, .ok ()⟩⟩ := by
  obtain ⟨h, e₀, e₁⟩ := systemStep_transfer p sat
  rw [e₀, e₁]
  exact .system h hcu push noSysvar

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.systemStep_discharged
