-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSystemTransferSound
import SolanaLift.Cpi.Callee
import SolanaLift.Ran.InvokeSystem

/-!
# From the evidence book's C record to an executed System transfer

The two written words in the record are the balances returned by
`executeInstrN`. The callee instruction takes its data from the same
12 bytes the caller supplied. No host result, balance equations, decoded
instruction, push, or callee execution is a premise. The caller's runtime
account table and stack at the boundary are specified by `AtTransfer`.
This proves the callee side of the invocation. The general runtime
simulation of the C syscall itself uses `Cpi.join_sound`.
-/
namespace SolanaLift.Cpi.RecordedTransfer

open Svm PanZk.Zkvm PanZk.Zkvm.SolanaSquared.SbpfEvidence.SystemCpi
open PanZk.Zkvm.SbpfWordSem (Word)
open SolanaLift.SbpfZkExec (ofByteList)

set_option autoImplicit false

/-- Exactly the byte slice in the transfer record. -/
def payload (w : Word) := bytesOf (dataPtr, dataBytes w)

private theorem byte (w : Word) (i : Nat) (hi : i < 12) :
    ((payload w).get! i).toNat = ((dataBytes w)[i]'hi).toNat :=
  congrArg BitVec.toNat (bytesOf_get (dataPtr, dataBytes w) i hi)

theorem decode_payload (w : Word) : System.decode (payload w) = some (.transfer w.toNat) := by
  have size : (payload w).size = 12 := bytesOf_size (dataPtr, dataBytes w)
  have tag : loadLE (payload w) 0 4 = 2 := by
    simp only [loadLE, Nat.reduceAdd, byte w 0 (by decide), byte w 1 (by decide),
      byte w 2 (by decide), byte w 3 (by decide)]
    rfl
  have value : loadLE (payload w) 4 8 = w.toNat := by
    simp only [loadLE, Nat.reduceAdd, byte w 4 (by decide), byte w 5 (by decide),
      byte w 6 (by decide), byte w 7 (by decide), byte w 8 (by decide), byte w 9 (by decide),
      byte w 10 (by decide), byte w 11 (by decide)]
    simp [dataBytes, SbpfHost.unspell, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    have := w.isLt
    omega
  rw [SolanaLift.Ran.decode_transfer size tag, value]

def instructionOf (cs : List Word) : InstrInfo :=
  ⟨2, #[⟨0, 0, true, true⟩, ⟨1, 1, true, false⟩], payload (get cs 12)⟩

def wallet (w : Word) : Account := ⟨w.toNat, ByteArray.empty, Pubkey.systemProgram, false⟩

/-- At entry to the nested executor the instruction is already in the
trace. The caller is still the only frame. Its balances are unchanged. -/
structure AtTransfer (cs : List Word) (t : TxnCtx) : Prop where
  program : t.keys[2]? = some Pubkey.systemProgram
  loader : ∃ p, t.accounts[2]? = some p ∧ p.owner = Pubkey.nativeLoader
  payer : t.accounts[0]? = some (wallet (get cs 8))
  recipient : t.accounts[1]? = some (wallet (get cs 9))
  keys : ∀ j < 2, ∃ k, t.keys[j]? = some k ∧ k.bytes = ofByteList (SbpfHost.digBytes (key cs (4*j)))
  stack : ∃ i, t.stack = [⟨i, t.instrLamports i⟩]
  trace : t.trace.size = 2
  noSysvar : t.keys.findIdx? (· = Pubkey.sysvarInstructions) = none

variable {mem : SemBookWP.Heap} {p cells out : Word} {cs : List Word} {t : TxnCtx}

theorem transfer (h : Post mem p cells cs out) (a : AtTransfer cs t) :
    SystemTransfer t (instructionOf cs) (get cs 12).toNat (wallet (get cs 8)) (wallet (get cs 9)) := by
  have debit := h.debit
  have credit := h.credit
  rw [h.amount] at debit credit
  refine { dec := decode_payload _
           count := rfl
           prog := a.program
           native := a.loader
           signer := rfl
           w₀ := rfl
           w₁ := rfl
           acc₀ := a.payer
           acc₁ := a.recipient
           ne := ?_
           empty := rfl
           owned := rfl
           fits := ?_
           funds := ?_ }
  · exact (by decide : (0 : Nat) ≠ 1)
  · show (get cs 9).toNat + (get cs 12).toNat < 2^64
    rw [← credit]
    exact (get cs 11).isLt
  · show (get cs 12).toNat ≤ (get cs 8).toNat
    omega

private theorem pushed (a : AtTransfer cs t) : ∃ u, t.push (instructionOf cs) = .ok u := by
  have prog : t.programKey? (instructionOf cs) = some Pubkey.systemProgram := a.program
  obtain ⟨i, stack⟩ := a.stack
  have reentry : ((i.programIdx == (instructionOf cs).programIdx) &&
      !(i.programIdx == (instructionOf cs).programIdx)) = false := by
    cases (i.programIdx == (instructionOf cs).programIdx) <;> rfl
  simp [TxnCtx.push, prog, stack, reentry, a.trace, maxInstructionStackDepth, maxInstructionTraceLength,
    pure, Except.pure]

def overhead : Nat := Sys.invokeUnits + 12 / Sys.cpiBytesPerUnit +
  2 * Sys.accountMetaByteSize / Sys.cpiBytesPerUnit + 2 * Sys.accountInfoByteSize / Sys.cpiBytesPerUnit

theorem charge_eq : charge.toNat = overhead + System.computeUnits := by decide

/-- The available units are those at the call site less invocation overhead.
The result uses the two words copied back by the record. -/
def callee (t : TxnCtx) (cs : List Word) (spent : Word) : Callee :=
  ⟨t, instructionOf cs, 200000 - spent.toNat - overhead,
    ⟨moved t (instructionOf cs) (wallet (get cs 8)) (wallet (get cs 9))
      (get cs 10).toNat (get cs 11).toNat, 200000 - spent.toNat - charge.toNat, .ok ()⟩⟩

theorem discharged (env : ExecEnv) (free : Nat) (h : Post mem p cells cs out) (a : AtTransfer cs t) :
    Discharged env free (callee t cs (mem p).2) := by
  obtain ⟨u, push⟩ := pushed a
  have cu : System.computeUnits ≤ 200000 - (mem p).2.toNat - overhead := by
    have := h.budget
    change 150 ≤ 200000 - (mem p).2.toNat - 946
    omega
  have debit := h.debit
  have credit := h.credit
  rw [h.amount] at debit credit
  have d : (get cs 10).toNat = (wallet (get cs 8)).lamports - (get cs 12).toNat := by
    change _ = (get cs 8).toNat - _
    omega
  unfold callee
  rw [d, credit, charge_eq, ← Nat.sub_sub]
  exact .system (transfer h a) cu push a.noSysvar

/-- A record from the actual sparse execution, with the executor's answer
at the exact same call site. The result includes a successful push/pop,
the amount paid to each wallet and the units remaining. -/
theorem executed (env : ExecEnv) (free : Nat) (h : Post mem p cells cs out) (a : AtTransfer cs t)
    {st : SbpfChipletSound.Stmt} (size : st.Sized)
    (same : SbpfChipletSound.heapCells mem p cells.toNat = SbpfWordSem.tapeCells st.tape)
    {ro : SbpfWordSem.Bytes} {base : SbpfWordSem.Sys} {fuel : Nat} {s last : SbpfWordSem.St}
    (run : SbpfWordSem.runRec (st.cfg 200000#64) st.codeWord ro SbpfChipletSound.isRecorded base
      fuel s st.tape = some last) :
    ∃ site back, Invoked (st.cfg 200000#64) st.codeWord ro base (record cs (mem p).2) s site back last ∧
      executeInstrN (free+1) env t (instructionOf cs) (200000 - (site.cu + 1#64).toNat - overhead) =
        (callee t cs (mem p).2).out := by
  obtain ⟨site, back, call⟩ := h.invoked size same run
  refine ⟨site, back, call, ?_⟩
  rw [call.spent]
  exact (discharged env free h a).runs

/- Cross-check the layout against the actual tracked syscall. This runs
the join as a test, outside the proofs. Like the Rust caller it moves an
amount with both 32-bit halves nonzero. -/
private def acceptsExample (change : SbpfWordSem.CallRecord → SbpfWordSem.CallRecord) : Bool := Id.run do
  let repeated := fun (b : UInt8) => (⟨⟨Array.replicate 32 b⟩, by simp [ByteArray.size]⟩ : Pubkey)
  let cs := List.replicate 4 0x0b0b0b0b0b0b0b0b#64 ++ List.replicate 4 0x1313131313131313#64 ++
    [10000000000#64, 2000#64, 5705032211#64, 4294969789#64, 4294967789#64]
  let ix : InstrInfo := ⟨3, #[⟨0,0,true,true⟩, ⟨1,1,true,false⟩, ⟨2,2,false,false⟩],
    ofByteList (SbpfHost.unspell (get cs 12))⟩
  let t : TxnCtx := {
    keys := #[repeated 11, repeated 19, Pubkey.systemProgram, repeated 42]
    accounts := #[wallet (get cs 8), wallet (get cs 9), ⟨1,.empty,Pubkey.nativeLoader,true⟩,
      ⟨1,.empty,Pubkey.bpfLoader,true⟩]
    stack := [⟨ix, 10000002001⟩]
    trace := #[⟨ix,1⟩] }
  let features : FeatureSet := { active := fun _ => false }
  let .ok sr := serializeParameters (SerializeCfg.ofFeatures features) t ix false | return false
  let ctx : InvokeCtx := {
    features, txn := t, instr := ix, isDeprecated := false,
    accMetas := sr.metas, regions := sr.regions, epochStakes := .unavailable }
  let blank : Memory := {
    rodata := .empty, stack := Bytes.zeros stackMax,
    heap := Bytes.zeros heapDefault, input := #[Refine.wholeInput (Bytes.zeros sr.buffer.size)] }
  let c : MemCfg := { lowerRodata := false, stackGaps := true }
  let nested := { t with trace := t.trace.push ⟨instructionOf cs, 2⟩ }
  let answer := callee nested cs 46#64
  let r := change (record cs 46#64)
  let some result := joins blank c 200000 ctx [(r, answer.answer)] | return false
  return decide (result.txn = answer.out.txn)

#guard acceptsExample id
#guard !acceptsExample (fun r => { r with units := r.units - 1#64 })
#guard !acceptsExample (fun r => { r with writes := r.writes.drop 1 })

end SolanaLift.Cpi.RecordedTransfer

#assert_std_axioms SolanaLift.Cpi.RecordedTransfer.discharged SolanaLift.Cpi.RecordedTransfer.executed
