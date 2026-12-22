-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cpi.BuiltinRows
import Trjitt.Decompile.Fee

/-!
# What a satisfied conservation step needs to answer for a Token-2022 transfer

A step of kind 1 with its Token-2022 flag states a transfer with the mint's fee withheld at the destination. This tree
holds no certificate of the deployed Token-2022 bytecode, so the callee is stated over what such a certificate gives:

* `FeeRun`: on this instruction the program's run is `Svm.bpfExecute` with the accounts written back from a buffer in
  which the source is debited, the destination credited the rest and the fee added to its withheld amount, the fee being
  the mint's schedule's (`Token2022.Schedule.charge`). **It is a hypothesis about the program.** For the copied input
  layout its content is what trjitt proves of the mainnet program in revisions later than the one pinned here
  (`Token2022FullSpec.withFee`, by `Token2022Cert`); on mainnet's mapped layout it is not proved anywhere yet.
* `MintRate`: the step's rate words are the mint's, for the epoch: what the receiver reads of a held image of the mint.
* `stepFee_is_charge`: the step's fee is then the program's, the rate's part of the amount rounded up, at most the
  mint's maximum.
* `feeStep_discharged`: the callee, with the step's balances and withheld amount after.
-/

namespace SolanaLift.Cpi
open Svm SolanaLift.Refine SolanaLift.PartialConservation
open Trjitt.Decompile (Token2022.Schedule)

set_option autoImplicit false

local notation "read64" => Trjitt.Sbpf.readU64LE

/-- The step's rate is the mint's for the epoch, and the mint runs no transfer hook. -/
structure MintRate (w : Nat → BitVec 64) (m : Token2022.Schedule) : Prop where
  rate : (w bpsW).toNat = m.basisPoints
  maximum : (w maxFeeW).toNat = m.maximum.toNat

/-- **The step withholds what the program does.** -/
theorem stepFee_is_charge {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w) {m : Token2022.Schedule} (r : MintRate w m) :
    (w feeW).toNat = m.charge (U (w amountW)) := by
  rw [(partialConservationRows_sound sat).fee, r.rate, r.maximum]
  exact Nat.min_comm _ _

/-- The port words of a Token-2022 transfer between two accounts are the instruction's and the accounts', the withheld
amount at byte `held` of the destination's data (its `TransferFeeAmount` extension). -/
structure FeePorts2022 (w : Nat → BitVec 64) (src dst : Account) (held : Nat) : Prop where
  kind : w kindW = 1#64
  program : w token2022W = 1#64
  other : w selfW = 0#64
  srcBalance : read64 src.data 64 = U (w srcBalPreW)
  dstBalance : read64 dst.data 64 = U (w dstBalPreW)
  withheld : read64 dst.data held = U (w dstWithheldPreW)

/-- What a certificate of the program gives of one transfer: the instruction, in the pushed context `t`, runs to success
and leaves the accounts of `acc` with their data read from `B'`. The source is account 0 and the destination account `d`. -/
structure FeeRun (env : ExecEnv) (free : Nat) {elf : ByteArray} (rc : RuntimeCertificate env.features elf) (t : TxnCtx)
    (instr : InstrInfo) (cu units : Nat) (acc : Nat → Account) (d held : Nat) (m : Token2022.Schedule) (amount : UInt64)
    (B' : ByteArray) : Prop where
  run : bpfExecute (executeInstrN free env) env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
    ⟨writeBack t instr B' acc instr.accounts.size, cu - heapCost env.heapSize - units, .ok ()⟩
  src : (read64 (recordData B' (recOff acc 0) (acc 0).data.size) 64).toNat + amount.toNat = (read64 (acc 0).data 64).toNat
  dst : (read64 (recordData B' (recOff acc d) (acc d).data.size) 64).toNat + m.charge amount =
    (read64 (acc d).data 64).toNat + amount.toNat
  withheld : (read64 (recordData B' (recOff acc d) (acc d).data.size) held).toNat = (read64 (acc d).data held).toNat + m.charge amount

/-- **A Token-2022 transfer is discharged by a satisfied step**, given the program's run: the callee, and the balances and
the withheld amount after it are the step's own words. -/
theorem feeStep_discharged {w : Nat → BitVec 64} (sat : partialConservationStep.Sat w) {env : ExecEnv} {free : Nat} {elf : ByteArray}
    {rc : RuntimeCertificate env.features elf} {t t₁ : TxnCtx} {instr : InstrInfo} {pk : Pubkey} {cu units d held : Nat}
    {acc : Nat → Account} {m : Token2022.Schedule} {B' : ByteArray}
    (ports : FeePorts2022 w (acc 0) (acc d) held) (rate : MintRate w m)
    (push : t.push instr = .ok t₁) (noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none)
    (prog : t.programKey? instr = some pk) (plain : precompiles.contains pk = false) (dep : Deployed env t instr elf)
    (fresh : ∀ i, i < instr.accounts.size →
      Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) = none)
    (hacc : ∀ i, i < instr.accounts.size → t.accounts[idxOf instr i]? = some (acc i))
    (r : FeeRun env free rc { t₁ with returnData := {} } instr cu units acc d held m (U (w amountW)) B') :
    Discharged env free ⟨t, instr, cu,
        ⟨{ writeBack { t₁ with returnData := {} } instr B' acc instr.accounts.size with stack := t.stack },
          cu - heapCost env.heapSize - units, .ok ()⟩⟩ ∧
      read64 (recordData B' (recOff acc 0) (acc 0).data.size) 64 = U (w srcBalPostW) ∧
      read64 (recordData B' (recOff acc d) (acc d).data.size) 64 = U (w dstBalPostW) ∧
      read64 (recordData B' (recOff acc d) (acc d).data.size) held = U (w dstWithheldPostW) := by
  have e := push_spec push noSysvar
  have ha : ({ t₁ with returnData := {} } : TxnCtx).accounts = t.accounts := by rw [e]
  have hacc' : ∀ i, i < instr.accounts.size → ({ t₁ with returnData := {} } : TxnCtx).accounts[idxOf instr i]? = some (acc i) :=
    fun i hi => by rw [ha]; exact hacc i hi
  refine ⟨.bytecode rc push noSysvar (by rw [e]; exact prog) plain (dep.congr (by rw [e]) (by rw [e])) r.run rfl
    (writeBack_stack _ _ _ _ _) (instrLamports_congr instr fun j =>
      (writeBack_lamports (buf := B') hacc' (fresh_distinct fresh) _ (Nat.le_refl _) j).trans (by rw [ha])), ?_⟩
  -- The step's arithmetic.
  have S := partialConservationRows_sound sat
  have hself : w selfW ≠ 1#64 := by rw [ports.other]; decide
  have mv : ∀ n, PartialConservation.moved w n = n := fun n => by unfold PartialConservation.moved; rw [ite_eq_right hself]
  have fee := stepFee_is_charge sat rate
  have net := S.split
  have a := S.srcBalance
  have b := S.dstBalance
  have c := S.dstWithheld
  simp only [balOut, balIn, ports.kind, ite_true, mv] at a b c
  have s := r.src
  have q := r.dst
  have h := r.withheld
  rw [ports.srcBalance] at s
  rw [ports.dstBalance] at q
  rw [ports.withheld] at h
  simp only [U_toNat] at s q h
  refine ⟨?_, ?_, ?_⟩ <;> apply UInt64.toNat_inj.mp <;> rw [U_toNat] <;> omega

end SolanaLift.Cpi

#assert_std_axioms SolanaLift.Cpi.stepFee_is_charge SolanaLift.Cpi.feeStep_discharged
