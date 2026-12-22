-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.Callee
import SolanaLift.PartialConservation

/-!
# A satisfied conservation step answers for an invoked SPL Token transfer

A `partialConservationStep` of kind 1 states a token transfer in its own port words. `TokenPorts` says which
of them are the words of the two token accounts and of the instruction, in the layout of the Transfer
circuit, and what the path of the bytecode that circuit was proved equal to asks beyond the step's rules: a
positive amount, a source with no delegate, accounts that are not executable. `tokenStep_accepts` is that
path's acceptance from the step's rules, so the Transfer circuit is satisfied (`relation_of_accepts`), and
`tokenStep_discharged` is the callee a caller's join needs: what the deployed SPL Token bytecode does,
nothing run, the balances after being the step's own.

A step of the Token-2022 program is not covered: its deployed bytecode has no certificate here.
-/

namespace SolanaLift.Cpi
open Svm SolanaLift.Refine SolanaLift.PartialConservation
open SolanaLift.Transfer (view at! Accepts stepOut relation_of_accepts)

set_option autoImplicit false

/-- The port words `w` of a step are those of an SPL Token transfer whose account and instruction words are
`v`, laid out as the Transfer circuit has them. -/
structure TokenPorts (v w : Nat → BitVec 64) : Prop where
  kind : w kindW = 1#64
  legacy : w token2022W = 0#64
  /-- The source's owner signs. -/
  byOwner : w useAltW = 0#64
  nonNative : w nativeW = 0#64
  other : w selfW = 0#64
  amount : w amountW = v 62
  auth : ∀ i, i < 4 → w (authW + i) = v (63 + i)
  srcLamports : w srcLampPreW = v 0
  dstLamports : w dstLampPreW = v 31
  srcMint : ∀ i, i < 4 → w (srcMintW + i) = v (1 + i)
  dstMint : ∀ i, i < 4 → w (dstMintW + i) = v (32 + i)
  srcOwner : ∀ i, i < 4 → w (srcOwnerW + i) = v (5 + i)
  srcProgram : ∀ i, i < 4 → w (srcProgW + i) = v (23 + i)
  dstProgram : ∀ i, i < 4 → w (dstProgW + i) = v (54 + i)
  srcBalance : w srcBalPreW = v 9
  dstBalance : w dstBalPreW = v 40
  /-- The state byte, beside a native tag of 0. -/
  srcState : (v 14 >>> 32) &&& 0xffff#64 = w srcStateW
  dstState : (v 45 >>> 32) &&& 0xff#64 = w dstStateW
  noDelegate : v 10 &&& 0xff#64 = 0#64
  positive : 1 ≤ (v 62).toNat
  /-- The authority is not a 355-byte multisignature account. -/
  ordinary : v 67 ≠ 355#64
  srcPlain : v 22 = 0#64
  dstPlain : v 53 = 0#64

private theorem masked (x : BitVec 64) : (x &&& 0xffffffffff#64) &&& 0xffffff0000000000#64 = 0#64 := by
  rw [BitVec.and_assoc, show 0xffffffffff#64 &&& 0xffffff0000000000#64 = 0#64 from by decide, BitVec.and_zero]

/-- **The Transfer path accepts what the step's rules admit**, and the step's balances after are the path's. -/
theorem tokenStep_accepts {v w : Nat → BitVec 64} (p : TokenPorts v w) (sat : partialConservationStep.Sat w)
    (t₀ : v 21 &&& 0xffffff0000000000#64 = 0#64) (t₁ : v 52 &&& 0xffffff0000000000#64 = 0#64) :
    Accepts v ∧ w srcBalPostW = v 9 - v 62 ∧ w dstBalPostW = v 40 + v 62 := by
  have S := partialConservationRows_sound sat
  have hself : w selfW ≠ 1#64 := by rw [p.other]; decide
  have amt : PartialConservation.moved w (w amountW).toNat = (w amountW).toNat := by unfold PartialConservation.moved; rw [ite_eq_right hself]
  have fee : (w feeW).toNat = 0 := by rw [S.fee, S.rate.2 p.legacy]; simp [transferFee]
  have net : (w netW).toNat = (w amountW).toNat := by have := S.split; omega
  have net' : PartialConservation.moved w (w netW).toNat = (w amountW).toNat := by unfold PartialConservation.moved; rw [ite_eq_right hself]; exact net
  have k2 : w kindW ≠ 2#64 := by rw [p.kind]; decide
  have k0 : w kindW ≠ 0#64 := by rw [p.kind]; decide
  have k4 : w kindW ≠ 4#64 := by rw [p.kind]; decide
  have hn : w nativeW ≠ 1#64 := by rw [p.nonNative]; decide
  have debit : (w srcBalPostW).toNat + (w amountW).toNat = (w srcBalPreW).toNat := by
    have := S.srcBalance; simpa [balOut, p.kind, amt] using this
  have credit : (w dstBalPreW).toNat + (w amountW).toNat = (w dstBalPostW).toNat := by
    have := S.dstBalance; simpa [balIn, p.kind, net'] using this
  have srcLive : 1 ≤ (w srcLampPreW).toNat := by
    have h1 := (S.live p.kind).1
    have h2 := S.srcLamports
    omega
  have prog := S.program.1 (.inl p.kind)
  rw [ite_eq_right (show ¬ w token2022W = 1#64 by rw [p.legacy]; decide)] at prog
  have four : ∀ {a : Nat} {c : Nat → BitVec 64}, Is4 w a c → ∀ i, i < 4 → w (a + i) = c i := by
    intro a c ⟨h0, h1, h2, h3⟩ i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨m0, m1, _⟩ := S.mint p.kind
  rw [p.srcBalance, p.amount] at debit
  rw [p.dstBalance, p.amount] at credit
  refine ⟨⟨p.positive, p.ordinary, fun i hi => ?_, fun i hi => ?_, p.srcState.trans (S.states.1 (.inl p.kind)),
    p.dstState.trans (S.states.2 p.kind), p.noDelegate, ⟨?_, p.srcPlain, t₀, fun i hi => ?_⟩,
    ⟨?_, p.dstPlain, t₁, fun i hi => ?_⟩, ?_⟩, ?_, ?_⟩
  · have := (p.srcMint i hi).symm.trans ((four m0 i hi).trans ((four m1 i hi).symm.trans (p.dstMint i hi)))
    simpa only [Nat.zero_add, Nat.reduceAdd] using this
  · have := (p.srcOwner i hi).symm.trans ((four (S.authority.2.1 (.inl p.kind) p.byOwner) i hi).symm.trans (p.auth i hi))
    simpa only [Nat.zero_add, Nat.reduceAdd] using this
  · rw [← p.srcLamports]; exact srcLive
  · have := (p.srcProgram i hi).symm.trans (four prog i hi)
    simpa only [Nat.zero_add, splProgramWord] using this
  · rw [← p.dstLamports]; exact (S.live p.kind).2
  · exact (p.dstProgram i hi).symm.trans ((four (S.program.2.2 p.kind) i hi).trans (four prog i hi))
  · show (v 62).toNat ≤ (v 9).toNat
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
  · apply BitVec.eq_of_toNat_eq
    have := (w dstBalPostW).isLt
    rw [BitVec.toNat_add]; omega

/-- The account words after the transfer. -/
abbrev tokenAfter (s x : List Word) : List Word := (List.range 62).map (stepOut s x)

theorem tokenAfter_balances {s x : List Word} {w : Nat → BitVec 64} (h₀ : w srcBalPostW = view s x 9 - view s x 62)
    (h₁ : w dstBalPostW = view s x 40 + view s x 62) :
    at! (tokenAfter s x) 9 = w srcBalPostW ∧ at! (tokenAfter s x) 40 = w dstBalPostW := by
  rw [h₀, h₁]; exact ⟨rfl, rfl⟩

open Trjitt.Decompile in
/-- **A callee proved by the conservation circuit**: an invoked transfer of the deployed SPL Token bytecode,
with the balances the step states and nothing run. -/
theorem tokenStep_discharged {s x : List Word} {w : Nat → BitVec 64} (hs : s.length = 62) (hx : x.length = 6)
    (p : TokenPorts (view s x) w) (sat : partialConservationStep.Sat w)
    (env : ExecEnv) {elf : ByteArray} (rc : RuntimeCertificate env.features elf) (tc : SplToken.Certificate elf)
    {t t₁ : TxnCtx} {instr : InstrInfo} {pk k₀ k₁ k₂ : Pubkey} {a₀ a₁ a₂ : Account} {n : UInt64}
    (prog : t.programKey? instr = some pk) (dep : Deployed env t instr elf)
    (call : TransferCall t instr k₀ k₁ k₂ a₀ a₁ a₂ (view s x) n)
    (src : AccountWords k₀ a₀ (view s x) 0) (dst : AccountWords k₁ a₁ (view s x) 31)
    (rules : TransferRules t instr pk a₂) (free cu : Nat) (hcu : cu < 2 ^ 63)
    (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : heapCost env.heapSize + 76 ≤ cu)
    (hvas : (SerializeCfg.ofFeatures env.features).vasAdjust = false) (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    ∃ B' : ByteArray,
      Discharged env free ⟨t, instr, cu,
        ⟨{ writeBack { t₁ with returnData := {} } instr B' (transferAcc a₀ a₁ a₂) instr.accounts.size with
            stack := t.stack }, cu - heapCost env.heapSize - 76, .ok ()⟩⟩ ∧
      AccountWords k₀ { a₀ with data := recordData B' 8 165 } (view (tokenAfter s x) x) 0 ∧
      AccountWords k₁ { a₁ with data := recordData B' 10512 165 } (view (tokenAfter s x) x) 31 ∧
      recordData B' (recOff (transferAcc a₀ a₁ a₂) 2) a₂.data.size = a₂.data ∧
      at! (tokenAfter s x) 9 = w srcBalPostW ∧ at! (tokenAfter s x) 40 = w dstBalPostW := by
  obtain ⟨acc, h₀, h₁⟩ := tokenStep_accepts p sat (by rw [← src.tail]; exact masked _) (by rw [← dst.tail]; exact masked _)
  obtain ⟨B', d, r₀, r₁, r₂⟩ := tokenTransfer_discharged (relation_of_accepts hs hx acc) env rc tc prog dep call src dst rules
    free cu hcu heap heapMax budget hvas push noSysvar
  exact ⟨B', d, r₀, r₁, r₂, tokenAfter_balances h₀ h₁⟩

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.tokenStep_accepts SolanaLift.Cpi.tokenStep_discharged
