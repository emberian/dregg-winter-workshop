import PanZk.Pool.Jsp2Plan
import PanZk.Pool.Pool5JoinSplitEvmPorts

/-!
Emit or check `DIR/jsp2.bin` from the JSP2 Quarter descriptor. By default the descriptor is `encodeQuarter`; `--from RAW` reads already
decompressed descriptor bytes instead (`gzip -dc pool5_joinsplit_evm_d16_q.jsp.gz`).

    lake exe jsp2-plan-emit [--check] [--from RAW] DIR
-/

open PanZk.Pool

def main (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let rec parse : List String → Option String → Option String → Option (Option String × String)
    | [], src, some dir => some (src, dir)
    | "--check" :: rest, src, dir => parse rest src dir
    | "--from" :: file :: rest, none, dir => parse rest (some file) dir
    | d :: rest, src, none => if d.startsWith "--" then none else parse rest src (some d)
    | _, _, _ => none
  let some (src, dir) := parse args none none
    | IO.eprintln "usage: jsp2-plan-emit [--check] [--from RAW] DIR"; return 2
  let raw ← match src with
    | some file => IO.FS.readBinFile file
    | none => Pool5JoinSplitEvm.Ports.encodeQuarter
  match Jsp2Plan.program raw with
  | .error e => IO.eprintln s!"jsp2-plan-emit: {e}"; return 1
  | .ok (bytes, regs) =>
    let path := System.FilePath.mk dir / "jsp2.bin"
    IO.println s!"jsp2.bin: {regs} live registers, {bytes.size} bytes"
    if check then
      if (← IO.FS.readBinFile path).toList != bytes.toList then
        IO.eprintln s!"stale JSP2 contraction: {path}"
        return 1
    else
      IO.FS.writeBinFile path bytes
    return 0
