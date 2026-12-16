import Trjitt.SbpfSem
open Trjitt.Sbpf

def execute (program : VerifiedProgram) (input : ByteArray) (output : Bool)
    (cu : Int64) : IO (ExitCode × VmState) := do
  let mem : GuestMem :=
    { rodata := ⟨8, input, false⟩, stack := ⟨0x1000, .mk (.replicate 101 0), true⟩
      heap := ⟨0x300000000, .empty, true⟩, input := ⟨0x400000000, .empty, true⟩ }
  let st : VmState :=
    { regs := #[0, if output then 0x1000 else 8, 96, 0, 0, 0, 0, 0, 0, 0, 0x2000]
      pc := 0, cu, frames := #[], mem }
  let .halt status out := runFuel program defaultSyscallHandler 100 st
    | throw (IO.userError "fuel")
  return (status, out)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected vector directory")
  let .ok accepts := verifyProgram .v3 (← IO.FS.readBinFile (dir ++ "/accepts"))
    | throw (IO.userError "accepts verifier")
  let .ok encode := verifyProgram .v3 (← IO.FS.readBinFile (dir ++ "/encode"))
    | throw (IO.userError "encode verifier")
  let vectors ← IO.FS.readBinFile (dir ++ "/vectors")
  unless vectors.size == 56 * 284 do throw (IO.userError "length")
  for i in [0:56] do
    let at0 := 284 * i
    let input := vectors.extract at0 (at0 + 181)
    let steps := vectors[at0 + 283]!.toUInt64.toInt64
    let (rc, a) ← execute accepts input false steps
    unless rc == .ok && a.cu == 0 && a.getReg 0 == vectors[at0 + 282]!.toUInt64 do
      throw (IO.userError s!"accepts {i} {repr rc} {a.getReg 0} {a.cu}")
    let (rc, e) ← execute encode input true 30
    unless rc == .ok && e.cu == 0 && e.mem.stack.data == vectors.extract (at0 + 181) (at0 + 282) do
      throw (IO.userError s!"encode {i} {repr rc} {e.cu}")
    let (rc, _) ← execute accepts input false (steps - 1)
    unless rc == .outOfCompute do throw (IO.userError s!"compute bound {i}")
  IO.println "trjitt v3: 56 decisions, 56 encodings and 56 one-unit-short budgets agree"
