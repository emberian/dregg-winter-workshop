import PanZk.Passkey.Program
import PanZk.Zkvm.BinaryCircuit
import PanZk.Compile.Recognize
import PanZk.Zkvm.GatesXorAnd

open PanZk.Compile PanZk.Zkvm PanZk.Zkvm.BinaryCircuit PanZk.Passkey
open Dsig.Compiler.RegionDescriptor

/-! `panzk-passkey-emit`, for the passkey glue program of shape `CDJLEN PREFIXLEN`
(`PanZk.Passkey.Shape`):

* `panzk-passkey-emit gates CDJLEN PREFIXLEN`: the binary gate table of the externalized program,
  in the format of `panzk-zkvm-emit gates` (`gates N inputs I outputs O`, then one row per gate).
* `panzk-passkey-emit xorand CDJLEN PREFIXLEN`: the same table lowered to XOR-AND rows
  (`GatesXorAnd.lower`), for VOLE-in-the-head.
* `panzk-passkey-emit schedule CDJLEN PREFIXLEN`: the memory schedule the prover's wiring needs,
  read off the program's plan (`Shape.plan`) with the variable numbering of `lower`:

      shape CDJLEN PREFIXLEN cdjCells pw nvars firstReq firstResp cellsUsed inputCells
      pub vBase vR0 vKC0 vStored vUV vResult vP0   -- the public variables, `Shape.vBase` ...
      load X Q R CELL          -- one per load: loaded variable, request, response, cell
      store Q QV CELL          -- one per store: request, value variable, cell
      read F Q CELL            -- one per cell a call reads
      write F Q CELL WORD      -- one per cell a call writes, with the index of the output word

  in program order.
* `panzk-passkey-emit check (gates | xorand | schedule) CDJLEN PREFIXLEN FILE`: re-emit and compare
  with `FILE` byte for byte (exit 1 on a difference). `scripts/emit-all` writes the files
  `panzk-passkey` reads. -/

def bitStr (b : Bool) : String := if b then "1" else "0"

/-- A gate row as `panzk-zkvm-emit gates` prints it. -/
def renderRow (g : GateRow) : String :=
  s!"{bitStr g.live} {bitStr g.c0} {bitStr g.c1x} {bitStr g.c1y} {bitStr g.c2} {g.opx} {g.opy}"

/-- The gate table lowered to XOR-AND rows over the same wires (`GatesXorAnd.lower`), the form
`binary_compile_sound_xorand` speaks about and VOLE-in-the-head checks. -/
def PanZk.Passkey.Shape.xorAndTable (sh : Shape) : String :=
  let L : Layout := sh.layout 0
  let gs := regionGatesBit (fragRegion L (externalize sh.program))
  PanZk.Zkvm.XorAnd.renderCircuit (PanZk.Zkvm.GatesXorAnd.lower (rows gs) (64 * nPorts L))

def PanZk.Passkey.Shape.gateTable (sh : Shape) : String :=
  let L : Layout := sh.layout 0
  let gs := regionGatesBit (fragRegion L (externalize sh.program))
  let header := s!"gates {gs.length} inputs {64 * nPorts L} outputs {64 * nPorts L}"
  String.intercalate "\n" (header :: (rows gs).map renderRow) ++ "\n"

/-- The schedule lines of a plan, with requests from `q` and responses from `r`. -/
def scheduleLines : List Ev → Nat → Nat → List String
  | [], _, _ => []
  | .load x c :: rest, q, r => s!"load {x} {q} {r} {c}" :: scheduleLines rest (q + 1) (r + 1)
  | .store qv c _ :: rest, q, r => s!"store {q} {qv} {c}" :: scheduleLines rest (q + 1) r
  | .call f ins outs :: rest, q, r =>
    (ins.zipIdx.map fun (c, i) => s!"read {f} {q + i} {c}") ++
    (outs.zipIdx.map fun (c, j) => s!"write {f} {q + ins.length + j} {c} {j}") ++
    scheduleLines rest (q + ins.length + outs.length) r

def PanZk.Passkey.Shape.schedule (sh : Shape) : String :=
  let head := s!"shape {sh.cdjLen} {sh.prefixLen} {sh.cdjCells} {sh.pw} {sh.nvars} {sh.firstReq} {sh.firstResp} {sh.cellsUsed} {sh.inputCells}"
  let pub := s!"pub {Shape.vBase} {Shape.vR 0} {Shape.vKC 0} {Shape.vStored} {Shape.vUV} {Shape.vResult} {Shape.vP 0}"
  String.intercalate "\n" (head :: pub :: scheduleLines sh.plan sh.firstReq sh.firstResp) ++ "\n"

def parseShape (a b : String) : Option Shape := do
  let cdjLen ← a.toNat?
  let prefixLen ← b.toNat?
  if prefixLen < cdjLen then some { cdjLen, prefixLen } else none

def main (args : List String) : IO UInt32 := do
  match args with
  | [mode, a, b] =>
    match parseShape a b with
    | none => IO.eprintln "CDJLEN and PREFIXLEN must be natural numbers with PREFIXLEN < CDJLEN"; return 2
    | some sh =>
      match mode with
      | "gates" => IO.print sh.gateTable; return 0
      | "xorand" => IO.print sh.xorAndTable; return 0
      | "schedule" => IO.print sh.schedule; return 0
      | _ => IO.eprintln s!"unknown mode {mode}"; return 2
  | ["check", mode, a, b, path] =>
    match parseShape a b with
    | none => IO.eprintln "CDJLEN and PREFIXLEN must be natural numbers with PREFIXLEN < CDJLEN"; return 2
    | some sh =>
      let text ← match mode with
        | "gates" => pure sh.gateTable
        | "xorand" => pure sh.xorAndTable
        | "schedule" => pure sh.schedule
        | _ => IO.eprintln s!"unknown mode {mode}"; return 2
      if (← IO.FS.readFile path) == text then IO.println s!"OK {path}"; return 0
      else IO.eprintln s!"DIFFERS {path}"; return 1
  | _ =>
    IO.eprintln "usage: panzk-passkey-emit (gates | xorand | schedule) CDJLEN PREFIXLEN | panzk-passkey-emit check (gates | xorand | schedule) CDJLEN PREFIXLEN FILE"
    return 2
