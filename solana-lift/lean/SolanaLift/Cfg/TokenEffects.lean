-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.ReceiverSound
import SolanaLift.Cpi.CloseRows
import SolanaLift.Layout.Accounts
import SolanaLift.Refine.Checked
import SolanaLift.Refine.TransferBank

/-!
# Mapped SPL Token effects of a receiver outcome

The receiver and the token path certificates must name the same ELF, program,
instruction, transaction, invoker and initial budget. Determinism then identifies
their outcomes, including the account table after the loader's read-back.
-/

namespace SolanaLift.Cfg
open SolanaLift.Refine
open PanZk.Zkvm.WordCompile PanZk.Zkvm.CycleSound
set_option autoImplicit false

/-- Source and destination are distinct writable accounts. Every other
transaction slot is unchanged, including the authority and any mint. -/
structure TokenPair (t : Svm.TxnCtx) (ix : Svm.InstrInfo) (d : Nat) (o : Svm.InstrOutcome) : Prop where
  source : Layout.Writes ix (idxOf ix 0)
  destination : Layout.Writes ix (idxOf ix d)
  apart : idxOf ix 0 ≠ idxOf ix d
  rest : ∀ j, j ≠ idxOf ix 0 → j ≠ idxOf ix d → o.txn.accounts[j]? = t.accounts[j]?

/-- The data-only writeback shared by the two transfer instructions. -/
structure TokenData (t : Svm.TxnCtx) (ix : Svm.InstrInfo) (d : Nat) (o : Svm.InstrOutcome)
    (acc : Nat → Svm.Account) (buf : ByteArray) (left : Nat) : Prop where
  outcome : o = ⟨writeBack t ix buf acc ix.accounts.size, left, .ok ()⟩
  pair : TokenPair t ix d o
  meter : o.cu = left
  resize : o.txn.resizeDelta = t.resizeDelta
  fields : ∀ j, (o.txn.accounts.getD j default).lamports = (t.accounts.getD j default).lamports ∧
    (o.txn.accounts.getD j default).data.size = (t.accounts.getD j default).data.size ∧
    (o.txn.accounts.getD j default).owner = (t.accounts.getD j default).owner

variable {t : Svm.TxnCtx} {ix : Svm.InstrInfo} {o : Svm.InstrOutcome}

private theorem token_writes {i : Nat} (hi : i < ix.accounts.size)
    (w : (ix.accounts.getD i default).isWritable = true) : Layout.Writes ix (idxOf ix i) := by
  refine ⟨i, hi, ?_, rfl⟩
  simpa only [Svm.TxnCtx.isWritableIdx, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some] using w

private theorem token_data {d left : Nat} {acc : Nat → Svm.Account} {buf : ByteArray}
    (out : o = ⟨writeBack t ix buf acc ix.accounts.size, left, .ok ()⟩)
    (hd : 0 < d) (bound : d < ix.accounts.size)
    (w₀ : (ix.accounts.getD 0 default).isWritable = true)
    (wd : (ix.accounts.getD d default).isWritable = true)
    (fresh : ∀ i, i < ix.accounts.size →
      Svm.Serialize.duplicateOf ix.accounts i (ix.accounts.getD i default) = none)
    (hacc : ∀ i, i < ix.accounts.size → t.accounts[idxOf ix i]? = some (acc i))
    (sizes : ∀ i, i < ix.accounts.size → (recordData buf (recOff acc i) (acc i).data.size).size = (acc i).data.size)
    (kept : ∀ i, i < ix.accounts.size → i ≠ 0 → i ≠ d →
      recordData buf (recOff acc i) (acc i).data.size = (acc i).data) :
    TokenData t ix d o acc buf left := by
  subst o
  have distinct := fresh_distinct fresh
  refine ⟨rfl, ⟨token_writes (Nat.lt_trans hd bound) w₀, token_writes bound wd,
    distinct 0 d hd bound, ?_⟩, rfl, (writeBack_keys t ix buf acc _).2,
    writeBack_fields hacc distinct sizes _ (Nat.le_refl _)⟩
  intro j n₀ nd
  change (writeBack t ix buf acc ix.accounts.size).accounts[j]? = _
  by_cases hit : ∃ i, i < ix.accounts.size ∧ idxOf ix i = j
  · obtain ⟨i, hi, rfl⟩ := hit
    have h₀ : i ≠ 0 := fun e => n₀ (congrArg (idxOf ix) e)
    have h₁ : i ≠ d := fun e => nd (congrArg (idxOf ix) e)
    rw [writeBack_written hacc distinct _ (Nat.le_refl _) i hi, hacc i hi, kept i hi h₀ h₁]
  · exact writeBack_other _ _ fun i hi e => hit ⟨i, hi, e⟩

variable {invoke : Svm.Invoker} {env : Svm.ExecEnv} {elf : ByteArray}
  {rc : RuntimeCertificate env.features elf} {cu : Nat}

variable {sr : Svm.Serialized} {k : Codec.Key} {witness : Codec.Witness}
  {table : Receiver.Table} {xs : List Receiver.Visit} {z : Receiver.Cut}

local notation "invocation" => (Receiver.Job.mk invoke env t ix cu rc.loaded sr)
local notation "returned" => (Receiver.Job.returned invocation z)

section
open SolanaLift.Transfer

/-- A mapped Transfer publishes exactly the two balance records of its leaf. -/
theorem receiver_transfer
    (receiver : Execution invocation k witness table xs z)
    (fm : Path.Mapped env.features)
    {s x tt : List Word} (rel : Relation transferStep ports s x tt)
    (tc : Trjitt.Decompile.SplToken.Certificate elf)
    {pk k₀ k₁ k₂ : Svm.Pubkey} {a₀ a₁ a₂ : Svm.Account} {n : UInt64}
    (prog : t.programKey? ix = some pk)
    (call : TransferCall t ix k₀ k₁ k₂ a₀ a₁ a₂ (view s x) n)
    (src : AccountWords k₀ a₀ (view s x) srcW) (dst : AccountWords k₁ a₁ (view s x) dstW)
    (rules : TransferRules t ix pk a₂) (hcu : cu < 2 ^ 63)
    (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost env.heapSize + 76 ≤ cu) :
    ∃ buf, TokenData t ix 1 returned (transferAcc a₀ a₁ a₂) buf (cu - Svm.heapCost env.heapSize - 76) ∧
      effect s tt = ⟨[leafChange (transferAcc a₀ a₁ a₂) (transferAcc k₀ k₁ k₂) buf 0,
        leafChange (transferAcc a₀ a₁ a₂) (transferAcc k₀ k₁ k₂) buf 1]⟩ := by
  obtain ⟨buf, run, effectEq, sizes, kept⟩ := transfer_effect_mapped rel invoke env rc tc prog
    call src dst rules cu hcu heap heapMax budget fm
  have count := call.count
  refine ⟨buf, token_data (receiver.result.symm.trans run) (by decide) (by omega) rules.writable₀
    rules.writable₁ (fun i hi => call.fresh i (by omega)) ?_ sizes ?_, effectEq⟩
  · intro i hi
    have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases3 with rfl | rfl | rfl
    · exact call.acc₀
    · exact call.acc₁
    · exact call.acc₂
  · intro i hi h₀ h₁
    obtain rfl : i = 2 := by omega
    exact kept

end

section
open SolanaLift.Checked

/-- The checked transfer reads the mint and writes source and destination. -/
theorem receiver_transferChecked
    (receiver : Execution invocation k witness table xs z)
    (fm : Path.Mapped env.features)
    {s x tt : List Word} (rel : Relation checkedStep checkedPorts s x tt)
    (tc : Trjitt.Decompile.SplToken.CheckedCertificate elf)
    {pk : Svm.Pubkey} {acc : Nat → Svm.Account} {key : Nat → Svm.Pubkey} {n : UInt64}
    (prog : t.programKey? ix = some pk) (call : CheckedCall t ix acc key (checkedView s x) n)
    (src : AccountWords (key 0) (acc 0) (checkedView s x) srcW)
    (mint : MintWords (key 1) (acc 1) (checkedView s x) mintW)
    (dst : AccountWords (key 2) (acc 2) (checkedView s x) dstW)
    (rules : CheckedRules t ix pk acc) (hcu : cu < 2 ^ 63)
    (heap : 32768 ≤ env.heapSize) (heapMax : env.heapSize ≤ Svm.heapMax)
    (budget : Svm.heapCost env.heapSize + 105 ≤ cu) :
    ∃ buf, TokenData t ix 2 returned acc buf (cu - Svm.heapCost env.heapSize - 105) ∧
      CheckedInputs n buf tt x ∧
      checkedEffect s tt = ⟨[leafChange acc key buf 0, leafChange acc key buf 1, leafChange acc key buf 2]⟩ := by
  obtain ⟨buf, run, inputs, sizes, effectEq, mintEq, authEq⟩ := checked_bpfExecute rel invoke env rc tc
    prog call src mint dst rules cu hcu heap heapMax budget (.inr fm)
  have count := call.count
  refine ⟨buf, token_data (receiver.result.symm.trans run) (by decide) (by omega) rules.writable₀
    rules.writable₂ call.fresh call.hacc sizes ?_, inputs, effectEq⟩
  intro i hi h₀ h₂
  have other : i = 1 ∨ i = 3 := by omega
  rcases other with rfl | rfl
  · exact mintEq
  · exact authEq

end

section
open SolanaLift.Cpi SolanaLift.PartialConservation

/-- On a close, read-back shrinks the source and moves all of its lamports.
The meter includes the heap charge and the path's syscall. -/
theorem receiver_closeAccount
    (receiver : Execution invocation k witness table xs z)
    {acc : Nat → Svm.Account} {key : Nat → Svm.Pubkey} {w : Nat → BitVec 64} {units : Nat}
    (p : ClosePorts t ix acc key w) (sat : partialConservationStep.Sat w)
    (rules : CloseRules env t ix acc elf rc (closeKind w) units cu) :
    returned = ⟨Path.closedTable t ix (acc 0) (acc 1), cu - Svm.heapCost env.heapSize - units, .ok ()⟩ ∧
    TokenPair t ix 1 returned ∧ (returned).cu = cu - Svm.heapCost env.heapSize - units ∧
    (returned).txn.resizeDelta = t.resizeDelta - (acc 0).data.size ∧
    (returned).txn.accounts[idxOf ix 0]? = some (Path.emptied (acc 0)) ∧
    (returned).txn.accounts[idxOf ix 1]? = some { acc 1 with lamports := (acc 1).lamports + (acc 0).lamports } := by
  have count := p.count
  have lamps := closeStep_lamports p.kind sat
  have fits := (w dstLampPostW).isLt
  have run := Path.close_run invoke env rc rules.mapped p.count rules.prog p.fresh p.hacc p.hkey
    rules.cert (closeStep_bytes p sat _ _) p.size (closeStep_program p sat) (by decide) p.w₀ p.w₁
    p.live (by rw [p.lam₀, p.lam₁]; omega) rules.growth rules.authLamports rules.big
    cu rules.cu_lt rules.heap rules.heapMax rules.budget
  have apart := fresh_distinct p.fresh 0 1 (by decide) (by omega)
  have at_ := Path.closedTable_get (p.hacc 0 (by omega)) (p.hacc 1 (by omega)) apart
  rw [receiver.result.symm.trans run]
  refine ⟨rfl, ⟨token_writes (by omega) p.w₀, token_writes (by omega) p.w₁, apart, ?_⟩, rfl,
    ?_, ?_, ?_⟩
  · intro j h₀ h₁
    exact (at_ j).trans (by rw [ite_eq_right (Ne.symm h₁), ite_eq_right (Ne.symm h₀)])
  · change t.resizeDelta + ((0 : Int) - (acc 0).data.size) = _
    omega
  · exact (at_ _).trans (by rw [ite_eq_right (Ne.symm apart), ite_eq_left rfl])
  · exact (at_ _).trans (by rw [ite_eq_left rfl])

end
#assert_std_axioms token_writes token_data receiver_transfer receiver_transferChecked receiver_closeAccount
end SolanaLift.Cfg
