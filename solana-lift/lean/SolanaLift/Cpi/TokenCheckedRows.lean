-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.BuiltinRows
import SolanaLift.Cpi.TokenRows
import SolanaLift.Refine.Checked

/-!
# A satisfied conservation step answers for an invoked SPL Token TransferChecked

`Cpi.TokenRows` covers the owner's `Transfer` (tag 3). A program that moves a token whose decimals it knows
sends `TransferChecked` (tag 12), which names the mint and states its decimals. Here a satisfied
`partialConservationStep` of kind 1 with its `checkedW` flag discharges that callee, nothing run.

* `checkedTransfer_discharged`: a satisfied TransferChecked circuit is the callee `Svm.bpfExecute` of the
  deployed bytecode makes, on either input layout, current mainnet's included (`Path.InputLayout`).
* `CheckedPorts`: which words of a step are the instruction's and the accounts'. `MintHeld` is what the path asks of
  the mint's account beyond the step's words: the receiver holds an image of the mint (`MintFacts` in the Rust,
  read from the receipt or from `HeldAccounts`), and these are facts of that image.
* `checkedStep_accepts`: the step's rules are the path's acceptance condition; `checkedStep_discharged`: the callee.

Covered: the owner of an account with no delegate moves a positive amount of a token that is not wrapped SOL between
two accounts. That is the path the deployed bytecode's certificate covers (`SplToken.CheckedCertificate`).
-/

namespace SolanaLift.Cpi
open Svm SolanaLift.Refine SolanaLift.PartialConservation
open SolanaLift.Checked (checkedView checkedStep checkedPorts CheckedInputs Accepts given stepOut)
open SolanaLift.Transfer (at! programWord)
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound
open Trjitt.Decompile

set_option autoImplicit false

/-- **An invoked TransferChecked of the deployed SPL Token bytecode is discharged by a satisfied circuit**, with no
run: the accounts before and after are the ones the circuit's words state, and the units are the bytecode's. -/
theorem checkedTransfer_discharged {s x tt : List Word} (rel : Relation checkedStep checkedPorts s x tt)
    (env : ExecEnv) {elf : ByteArray} (rc : RuntimeCertificate env.features elf) (tc : SplToken.CheckedCertificate elf)
    {t t₁ : TxnCtx} {instr : InstrInfo} {pk : Pubkey} {acc : Nat → Account} {key : Nat → Pubkey} {n : UInt64}
    (prog : t.programKey? instr = some pk) (dep : Deployed env t instr elf)
    (call : CheckedCall t instr acc key (checkedView s x) n)
    (src : AccountWords (key 0) (acc 0) (checkedView s x) 0) (mint : MintWords (key 1) (acc 1) (checkedView s x) 31)
    (dst : AccountWords (key 2) (acc 2) (checkedView s x) 52) (rules : CheckedRules t instr pk acc)
    (free cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : heapCost env.heapSize + 105 ≤ cu) (layout : Path.InputLayout env.features) (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    ∃ B' : ByteArray,
      Discharged env free ⟨t, instr, cu,
        ⟨{ writeBack { t₁ with returnData := {} } instr B' acc instr.accounts.size with stack := t.stack },
          cu - heapCost env.heapSize - 105, .ok ()⟩⟩ ∧
      CheckedInputs n B' tt x ∧
      recordData B' (recOff acc 1) (acc 1).data.size = (acc 1).data ∧
      recordData B' (recOff acc 3) (acc 3).data.size = (acc 3).data := by
  have e := push_spec push noSysvar
  have ha : ({ t₁ with returnData := {} } : TxnCtx).accounts = t.accounts := by rw [e]
  have hk : ({ t₁ with returnData := {} } : TxnCtx).keys = t.keys := by rw [e]
  have hz : ({ t₁ with returnData := {} } : TxnCtx).resizeDelta = t.resizeDelta := by rw [e]
  have prog₁ : t₁.programKey? instr = some pk := by rw [e]; exact prog
  have call' := call.of_accounts ha hk
  obtain ⟨B', hrun, post, -, -, k₁, k₃⟩ := checked_bpfExecute rel (executeInstrN free env) env rc tc
    (t := { t₁ with returnData := {} }) prog₁ call' src mint dst
    { rules with growth := by rw [hz]; exact rules.growth } cu hcu heap heapMax budget layout
  have plain : precompiles.contains pk = false := by rw [rules.program]; decide
  refine ⟨B', .bytecode rc push noSysvar prog₁ plain (dep.congr (by rw [e]) (by rw [e])) hrun rfl
    (writeBack_stack _ _ _ _ _) ?_, post, k₁, k₃⟩
  refine instrLamports_congr instr fun j => ?_
  exact (writeBack_lamports (buf := B') call'.hacc (fresh_distinct call.fresh) _ (Nat.le_refl _) j).trans (by rw [ha])

/-- The port words `w` of a step are those of an SPL Token TransferChecked whose account and instruction words are
`v`, laid out as the TransferChecked circuit has them: source, mint, destination, amount, decimals, authority. -/
structure CheckedPorts (v w : Nat → BitVec 64) : Prop where
  kind : w kindW = 1#64
  checked : w checkedW = 1#64
  legacy : w token2022W = 0#64
  /-- The source's owner signs. -/
  byOwner : w useAltW = 0#64
  nonNative : w nativeW = 0#64
  other : w selfW = 0#64
  amount : w amountW = v 83
  decimals : w ixDecW = v 84
  auth : ∀ i, i < 4 → w (authW + i) = v (85 + i)
  srcLamports : w srcLampPreW = v 0
  dstLamports : w dstLampPreW = v 52
  srcMint : ∀ i, i < 4 → w (srcMintW + i) = v (1 + i)
  dstMint : ∀ i, i < 4 → w (dstMintW + i) = v (53 + i)
  srcOwner : ∀ i, i < 4 → w (srcOwnerW + i) = v (5 + i)
  srcProgram : ∀ i, i < 4 → w (srcProgW + i) = v (23 + i)
  dstProgram : ∀ i, i < 4 → w (dstProgW + i) = v (75 + i)
  srcBalance : w srcBalPreW = v 9
  dstBalance : w dstBalPreW = v 61
  /-- The state byte, beside a native tag of 0. -/
  srcState : (v 14 >>> 32) &&& 0xffff#64 = w srcStateW
  dstState : (v 66 >>> 32) &&& 0xff#64 = w dstStateW
  /-- The mint's address and its decimals byte. -/
  mintKey : ∀ i, i < 4 → w (mintKeyW + i) = v (48 + i)
  mintDecimals : (v 37 >>> 32) &&& 0xff#64 = w mintDecW
  noDelegate : v 10 &&& 0xff#64 = 0#64
  positive : 1 ≤ (v 83).toNat
  /-- The authority is not a 355-byte multisignature account. -/
  ordinary : v 89 ≠ 355#64
  srcPlain : v 22 = 0#64
  dstPlain : v 74 = 0#64

/-- What the held image of the mint shows: a live, initialized data account of the token program. -/
structure MintHeld (v : Nat → BitVec 64) : Prop where
  live : 1 ≤ (v 31).toNat
  plain : v 43 = 0#64
  program : ∀ i, i < 4 → v (44 + i) = programWord i
  initialized : (v 37 >>> 40) &&& 0xff#64 = 1#64

private theorem mask5 (x : BitVec 64) : (x &&& 0xffffffffff#64) &&& 0xffffff0000000000#64 = 0#64 := by
  rw [BitVec.and_assoc, show 0xffffffffff#64 &&& 0xffffff0000000000#64 = 0#64 from by decide, BitVec.and_zero]

private theorem mask2 (x : BitVec 64) : (x &&& 0xffff#64) &&& 0xffffffffffff0000#64 = 0#64 := by
  rw [BitVec.and_assoc, show 0xffff#64 &&& 0xffffffffffff0000#64 = 0#64 from by decide, BitVec.and_zero]

/-- The two balances of a plain token transfer between two accounts, from the step: nothing withheld, the source debited
within its funds and the destination credited without overflow. -/
theorem plainTransfer_balances {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w) (kind : w kindW = 1#64)
    (legacy : w token2022W = 0#64) (other : w selfW = 0#64) :
    (w srcBalPostW).toNat + (w amountW).toNat = (w srcBalPreW).toNat ∧
      (w dstBalPreW).toNat + (w amountW).toNat = (w dstBalPostW).toNat := by
  have S := partialConservationRows_sound sat
  have hself : w selfW ≠ 1#64 := by rw [other]; decide
  have mv : ∀ n, PartialConservation.moved w n = n := fun n => by unfold PartialConservation.moved; rw [ite_eq_right hself]
  have fee : (w feeW).toNat = 0 := by rw [S.fee, S.rate.2 legacy]; simp [transferFee]
  have net := S.split
  have debit := S.srcBalance
  have credit := S.dstBalance
  simp only [balOut, balIn, kind, ite_true, mv] at debit credit
  omega

/-- **The TransferChecked path accepts what the step's rules admit**, and the step's balances after are the path's. -/
theorem checkedStep_accepts {v w : Nat → BitVec 64} (p : CheckedPorts v w) (m : MintHeld v)
    (sat : partialConservationStep.Sat w) (t₀ : v 21 &&& 0xffffff0000000000#64 = 0#64)
    (t₁ : v 42 &&& 0xffffffffffff0000#64 = 0#64) (t₂ : v 73 &&& 0xffffff0000000000#64 = 0#64) :
    Accepts v ∧ w srcBalPostW = v 9 - v 83 ∧ w dstBalPostW = v 61 + v 83 := by
  have S := partialConservationRows_sound sat
  obtain ⟨debit, credit⟩ := plainTransfer_balances sat p.kind p.legacy p.other
  have srcLive : 1 ≤ (w srcLampPreW).toNat := by
    have h1 := (S.live p.kind).1
    have h2 := S.srcLamports
    omega
  have prog := S.program.1 (.inl p.kind)
  rw [ite_eq_right (show ¬ w token2022W = 1#64 by rw [p.legacy]; decide)] at prog
  obtain ⟨m0, m1, _⟩ := S.mint p.kind
  have own := S.authority.2.1 (.inl p.kind) p.byOwner
  rw [p.srcBalance, p.amount] at debit
  rw [p.dstBalance, p.amount] at credit
  refine ⟨{
    positive := p.positive
    ordinary := p.ordinary
    mint := fun i hi => ?_
    owner := fun i hi => ?_
    mintKey := fun i hi => ?_
    srcState := p.srcState.trans (S.states.1 (.inl p.kind))
    dstState := p.dstState.trans (S.states.2 p.kind)
    noDelegate := p.noDelegate
    decimals := p.mintDecimals.trans ((S.decimals p.checked).symm.trans p.decimals)
    mintInitialized := m.initialized
    srcImage := ⟨by rw [← p.srcLamports]; exact srcLive, p.srcPlain, t₀, fun i hi => ?_⟩
    mintImage := ⟨m.live, m.plain, t₁, fun i hi => ?_⟩
    dstImage := ⟨by rw [← p.dstLamports]; exact (S.live p.kind).2, p.dstPlain, t₂, fun i hi => ?_⟩
    funds := ?_ }, ?_, ?_⟩
  · have := (p.srcMint i hi).symm.trans ((is4_at m0 i hi).trans ((is4_at m1 i hi).symm.trans (p.dstMint i hi)))
    simpa only [Nat.zero_add, Nat.reduceAdd] using this
  · have := (p.srcOwner i hi).symm.trans ((is4_at own i hi).symm.trans (p.auth i hi))
    simpa only [Nat.zero_add, Nat.reduceAdd] using this
  · have := (p.mintKey i hi).symm.trans ((is4_at m0 i hi).symm.trans (p.srcMint i hi))
    simpa only [Nat.zero_add, Nat.reduceAdd] using this
  · have := (p.srcProgram i hi).symm.trans (is4_at prog i hi)
    simpa only [Nat.zero_add, splProgramWord] using this
  · exact m.program i hi
  · exact (p.dstProgram i hi).symm.trans ((is4_at (S.program.2.2 p.kind) i hi).trans (is4_at prog i hi))
  · show (v 83).toNat ≤ (v 9).toNat
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
  · apply BitVec.eq_of_toNat_eq
    have := (w dstBalPostW).isLt
    rw [BitVec.toNat_add]; omega

/-- The account words after the transfer. -/
abbrev checkedAfter (s x : List Word) : List Word := (List.range 83).map (stepOut s x)

/-- **A callee proved by the conservation circuit**: an invoked TransferChecked of the deployed SPL Token bytecode, with
the balances the step states and nothing run. -/
theorem checkedStep_discharged {s x : List Word} {w : Nat → BitVec 64} (hs : s.length = 83) (hx : x.length = 7)
    (p : CheckedPorts (checkedView s x) w) (m : MintHeld (checkedView s x)) (sat : partialConservationStep.Sat w)
    (env : ExecEnv) {elf : ByteArray} (rc : RuntimeCertificate env.features elf) (tc : SplToken.CheckedCertificate elf)
    {t t₁ : TxnCtx} {instr : InstrInfo} {pk : Pubkey} {acc : Nat → Account} {key : Nat → Pubkey} {n : UInt64}
    (prog : t.programKey? instr = some pk) (dep : Deployed env t instr elf)
    (call : CheckedCall t instr acc key (checkedView s x) n)
    (src : AccountWords (key 0) (acc 0) (checkedView s x) 0) (mint : MintWords (key 1) (acc 1) (checkedView s x) 31)
    (dst : AccountWords (key 2) (acc 2) (checkedView s x) 52) (rules : CheckedRules t instr pk acc)
    (free cu : Nat) (hcu : cu < 2 ^ 63) (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : heapCost env.heapSize + 105 ≤ cu) (layout : Path.InputLayout env.features) (push : t.push instr = .ok t₁)
    (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none) :
    ∃ B' : ByteArray,
      Discharged env free ⟨t, instr, cu,
        ⟨{ writeBack { t₁ with returnData := {} } instr B' acc instr.accounts.size with stack := t.stack },
          cu - heapCost env.heapSize - 105, .ok ()⟩⟩ ∧
      CheckedInputs n B' (checkedAfter s x) x ∧
      recordData B' (recOff acc 1) (acc 1).data.size = (acc 1).data ∧
      recordData B' (recOff acc 3) (acc 3).data.size = (acc 3).data ∧
      at! (checkedAfter s x) 9 = w srcBalPostW ∧ at! (checkedAfter s x) 61 = w dstBalPostW := by
  obtain ⟨acc', h₀, h₁⟩ := checkedStep_accepts p m sat (by rw [← src.tail]; exact mask5 _)
    (by rw [← mint.tail]; exact mask2 _) (by rw [← dst.tail]; exact mask5 _)
  obtain ⟨B', d, post, k₁, k₃⟩ := checkedTransfer_discharged (SolanaLift.Checked.relation_of_accepts hs hx acc') env rc tc
    prog dep call src mint dst rules free cu hcu heap heapMax budget layout push noSysvar
  exact ⟨B', d, post, k₁, k₃, by rw [h₀]; rfl, by rw [h₁]; rfl⟩

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.checkedTransfer_discharged SolanaLift.Cpi.checkedStep_accepts
  SolanaLift.Cpi.checkedStep_discharged
