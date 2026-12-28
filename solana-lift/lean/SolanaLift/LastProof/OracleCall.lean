-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Refine.HashKey
import Dsig.Tooth

/-!
# An oracle for the SHA syscall of an assembled verifier

The handler reads the guest descriptors and charges the same units as
trjitt. It hashes the concatenation once. At SHA-256 the entire handler
and the fuelled run coincide with those used in `MachineCalls.Call.ran`.
This is a specialization result, separate from a refinement of arbitrary
oracle executions to the value interpreter.
-/
namespace SolanaLift.LastProof.OracleCall
open Trjitt Trjitt.Sbpf Trjitt.SvmSyscalls

set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 500000

abbrev Hash := List UInt8 → List UInt8
abbrev Answer := Option (VmState × ByteArray)

def feedH (H : Hash) (cfg : AgaveConfig) (descs : ByteArray) (dOff : Nat) :
    Nat → Nat → VmState → ByteArray → Answer
  | 0, _, st, msg => some (st, ⟨(H msg.data.toList).toArray⟩)
  | k+1, idx, st, msg =>
    let sptr := readU64LE descs (dOff + idx * 16)
    let slen := readU64LE descs (dOff + idx * 16 + 8)
    match consumeCu st (if slen / 2 ≥ 10 then slen / 2 else 10) with
    | none => none
    | some next =>
      if slen == 0 then feedH H cfg descs dOff k (idx+1) next msg
      else match resolveReadSlice cfg next.mem sptr slen with
        | none => none
        | some (buf, off) =>
          feedH H cfg descs dOff k (idx+1) next (msg ++ buf.extract off (off + slen.toNat))

def finish : Except (ExitCode × VmState) (VmState × Sha256State) → Answer
  | .ok (st, sha) => some (st, sha256Final sha)
  | .error _ => none

theorem feedH_sha (cfg : AgaveConfig) (descs : ByteArray) (dOff k idx : Nat)
    (st : VmState) (msg : ByteArray) (sha : Sha256State) (hs : Streamed sha msg) :
    feedH Dsig.Sha256.sha256 cfg descs dOff k idx st msg =
      finish (sha256FeedSlices cfg descs dOff k idx st sha) := by
  induction k generalizing idx st msg sha with
  | zero =>
    rw [feedH, Refine.sha256FeedSlices_zero, finish, ← hs.final_eq, Array.toArray_toList]
  | succ k ih =>
    rw [feedH, Refine.sha256FeedSlices_succ]
    dsimp only
    generalize readU64LE descs (dOff + idx * 16) = ptr
    generalize readU64LE descs (dOff + idx * 16 + 8) = len
    cases consumeCu st (if len / 2 ≥ 10 then len / 2 else 10) with
    | none => rfl
    | some next =>
      dsimp only
      by_cases h : len = 0
      · simp only [h, beq_self_eq_true, ↓reduceIte]
        exact ih _ _ _ _ hs
      rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h)]
      cases he : resolveReadSlice cfg next.mem ptr len with
      | none => rfl
      | some pair =>
        obtain ⟨buf,off⟩ := pair
        exact ih _ _ _ _ (hs.update buf off len.toNat (Decompile.Contract.resolve_fit h he))

/-- On a failed check use the runtime's own error state and code. Only
the digest on a successful write depends on the supplied function. -/
def hashCallH (H : Hash) (c : SyscallCfg) (st : VmState) : StepOutcome :=
  let failed := solanaBuiltinSyscallHandler c SYS_SOL_SHA256 st
  let r1 := st.getReg 1
  let r2 := st.getReg 2
  let r3 := st.getReg 3
  if r2 > MAX_SHA256_SLICES then failed
  else match consumeCu st 85 with
    | none => failed
    | some s =>
      if !canWriteGuestSlice c.vm s.mem r3 32 then failed
      else match resolveReadSlice c.vm s.mem r1 (r2 * 16) with
        | none => failed
        | some (descs, dOff) =>
          if !hostAligned c s.mem r1 (r2 * 16) 8 then failed
          else match feedH H c.vm descs dOff r2.toNat 0 s ByteArray.empty with
            | none => failed
            | some (t, digest) =>
              match writeGuestSlice c.vm t.mem r3 digest with
              | none => failed
              | some mem => .cont ({ t with mem := mem }.setReg 0 0)

theorem hashCallH_sha (c : SyscallCfg) (s : VmState) :
    hashCallH Dsig.Sha256.sha256 c s = solanaBuiltinSyscallHandler c SYS_SOL_SHA256 s := by
  unfold hashCallH
  dsimp only
  split
  · rfl
  rename_i slices
  cases h1 : consumeCu s 85 with
  | none => rfl
  | some t =>
    dsimp only
    split
    · rfl
    rename_i write
    cases h2 : resolveReadSlice c.vm t.mem (s.getReg 1) (s.getReg 2 * 16) with
    | none => rfl
    | some pair =>
      obtain ⟨descs,dOff⟩ := pair
      dsimp only
      split
      · rfl
      rename_i aligned
      rw [feedH_sha _ _ _ _ _ _ _ _ Streamed.init]
      cases h3 : sha256FeedSlices c.vm descs dOff (s.getReg 2).toNat 0 t sha256Init with
      | error => rfl
      | ok out =>
        obtain ⟨u,y⟩ := out
        dsimp only [finish]
        cases h4 : writeGuestSlice c.vm u.mem (s.getReg 3) (sha256Final y) with
        | none => rfl
        | some mem =>
          simp (config := { decide := true }) only [solanaBuiltinSyscallHandler, handleMainnetSyscall,
            ite_eq_right slices, h1, ite_eq_right write, h2, ite_eq_right aligned, h3, h4,
            ite_false, ite_true]

def builtinH (H : Hash) (c : SyscallCfg) : SyscallHandler := fun key st =>
  if key = SYS_SOL_SHA256 then hashCallH H c st else solanaBuiltinSyscallHandler c key st

def asmHandlerH (H : Hash) (c : SyscallCfg) : SyscallHandler :=
  Refine.restrict SolanaLift.Asm.sysKeys (Refine.hashOnFrame c.vm (builtinH H c))

theorem asmHandlerH_sha (c : SyscallCfg) : asmHandlerH Dsig.Sha256.sha256 c = Refine.asmHandler c := by
  have eq : builtinH Dsig.Sha256.sha256 c = solanaBuiltinSyscallHandler c := by
    funext key s
    unfold builtinH
    split
    · subst key
      exact hashCallH_sha c s
    · rfl
  unfold asmHandlerH
  rw [eq]
  rfl

def runH (H : Hash) (prog : VerifiedProgram) :=
  runFuel prog (asmHandlerH H (.ofProgram prog))

theorem runH_sha (prog : VerifiedProgram) :
    runH Dsig.Sha256.sha256 prog = runFuel prog (Refine.asmHandler (.ofProgram prog)) := by
  rw [runH, asmHandlerH_sha]

/-- Even the request with no slices calls the supplied oracle. -/
#tooth tooth_empty : ∀ (c : AgaveConfig) (st : VmState),
    feedH (fun _ => List.replicate 32 0) c ByteArray.empty 0 0 0 st ByteArray.empty ≠
    feedH (fun _ => List.replicate 32 1) c ByteArray.empty 0 0 0 st ByteArray.empty := by
  intro c st same
  have eq := congrArg (fun v : VmState × ByteArray => v.2.data[0]?) (Option.some.inj same)
  change some (0 : UInt8) = some 1 at eq
  cases eq

#assert_std_axioms feedH_sha hashCallH_sha asmHandlerH_sha runH_sha tooth_empty
end SolanaLift.LastProof.OracleCall
