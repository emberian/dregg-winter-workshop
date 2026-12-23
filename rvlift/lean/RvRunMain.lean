import RvLift

/-!
`rv-run PROGRAM.elf [INPUT_FILE] [--fuel N]`: run the RV64IM machine on an ELF64 file.

It prints the SHA-256 of the ELF bytes, the number of instructions executed, how the
machine stopped and the public output. The run is `RvLift.Run.runI` from
`RvLift.Elf.initI` (with a decode cache of the executable segments); by `RvLift.Run.runI_eq` and `RvLift.Elf.abs_initI` the count, status
and output printed are those of `RvLift.Isa.run fuel (elf.initState input)`.
-/

open RvLift RvLift.Isa RvLift.Run

def faultStr : Fault → String
  | .fetchMisaligned pc => s!"fetch at misaligned pc {pc.toHex}"
  | .jumpMisaligned pc t => s!"jump at {pc.toHex} to misaligned {t.toHex}"
  | .illegal pc w => s!"illegal instruction {w.toHex} at {pc.toHex}"
  | .ebreak pc => s!"ebreak at {pc.toHex}"
  | .ecall pc a7 a0 => s!"unsupported ecall a7={a7.toNat} a0={a0.toNat} at {pc.toHex}"

def statusStr : Status → String
  | .running => "running (fuel exhausted)"
  | .halted c => s!"halted exit {c.toNat}"
  | .fault f => s!"fault: {faultStr f}"

structure Opts where
  elf : Option String := none
  input : Option String := none
  fuel : Nat := 10_000_000_000

partial def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--fuel" :: n :: rest, o => match n.toNat? with
    | some k => parseOpts rest { o with fuel := k }
    | none => .error s!"--fuel {n}"
  | a :: rest, o =>
    if a.startsWith "--" then .error s!"unknown option {a}" else
    if o.elf.isNone then parseOpts rest { o with elf := some a }
    else if o.input.isNone then parseOpts rest { o with input := some a }
    else .error s!"unexpected argument {a}"

def main (args : List String) : IO UInt32 := do
  let o ← match parseOpts args {} with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  let some path := o.elf | IO.eprintln "usage: rv-run PROGRAM.elf [INPUT_FILE] [--fuel N]"; return 2
  let bytes ← IO.FS.readBinFile path
  IO.println s!"program sha256 {Sha256.hex (Sha256.hash bytes)}"
  let elf ← match Elf.parse bytes with
    | .ok e => pure e
    | .error e => IO.eprintln s!"{path}: {e}"; return 2
  unless elf.is64 do IO.eprintln s!"{path}: an ELF32 file; this machine is RV64IM"; return 2
  let input ← match o.input with
    | some f => pure (← IO.FS.readBinFile f).toList
    | none => pure []
  let s0 := elf.initI input
  let cache := elf.codeCache s0.mem
  let t0 ← IO.monoNanosNow
  let (n, s) := runI cache o.fuel s0
  let t1 ← IO.monoNanosNow
  let out := String.fromUTF8? (ByteArray.mk s.output) |>.getD "<not UTF-8>"
  IO.println s!"instructions {n}"
  IO.println s!"status {statusStr s.status}"
  IO.println s!"output {repr out}"
  let ns := t1 - t0
  IO.println s!"time {ns / 1000000} ms, {if ns == 0 then 0 else n * 1000 / ns} M instructions/s"
  return match s.status with
    | .halted c => if c == 0 then 0 else 1
    | _ => 1
