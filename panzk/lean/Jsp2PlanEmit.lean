import PanZk.Pool.Jsp2Plan
import PanZk.Pool.Pool5JoinSplitEvmPorts

/-!
Emit or check `dsig-solana-wire/src/row_bank/word/{jsp2.bin, jsp2_sbf.bin}` from the JSP2
Quarter descriptor. By default the descriptor is `encodeQuarter`; `--from RAW` reads already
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
  match Jsp2Plan.programs raw with
  | .error e => IO.eprintln s!"jsp2-plan-emit: {e}"; return 1
  | .ok ((plan, planRegs), (sbf, sbfRegs)) =>
    let mut ok := true
    for (name, bytes, regs) in [("jsp2.bin", plan, planRegs), ("jsp2_sbf.bin", sbf, sbfRegs)] do
      let path := System.FilePath.mk dir / name
      IO.println s!"{name}: {regs} live registers, {bytes.size} bytes"
      if check then
        let old ← IO.FS.readBinFile path
        if old.toList != bytes.toList then
          IO.eprintln s!"stale JSP2 contraction: {path}"
          ok := false
      else
        IO.FS.writeBinFile path bytes
    return if ok then 0 else 1
