import PanZk.Compile.Correct
import PanZk.Compile.PanCorrect

/-! # Where the ports of a compiled statement live

The statement of a compiled program holds each input and output port word as its low and high
32-bit halves (`wordHalves`) in two public cells of table `w`: input word `i` at
`regionInputCells`, on row `i`, and output word `j` at `regionOutputCells`, on row
`regionOutputRow r j`. `statementOf_input` / `statementOf_output` (and `panStatement_input` /
`panStatement_output` for an entry body) prove that the statement holds exactly the halves of
the port word there, so a consumer can read or write the statement through this map instead of
through the table layout. On the other rows of table `w` both public columns of the region statement
are `0` (dsig's `regionStatement_other`); this file does not restate that. -/

namespace PanZk.Compile

open PanZk.Pancake
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld
open Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-- What a port word is, for the port map file. -/
def portName (L : Layout) (i : Nat) : String :=
  if i < L.nvars then s!"var{i}"
  else if i < L.nvars + L.ncells then s!"cell{i - L.nvars}"
  else if i = L.nvars + L.ncells then "clock"
  else "ok"

/-- The input cells of the statement hold the halves of input port word `i`. -/
theorem statementOf_input (L : Layout) (p : FStmt) (sIn sOut : MSt) (hwf : p.WF L)
    (hb : p.BoundsWord) (i : Fin (nPorts L)) :
    (regionInputCells (fragRegion L p) i).map (fun c => statementOf L p sIn sOut c.1 c.2.1 c.2.2) =
      wordHalves (inputWords L sIn i) :=
  regionStatement_inputCells _ (fragRegion_isWord L p hwf hb) _ _ i

/-- The output cells of the statement hold the halves of output port word `j`, the words of
`sOut` with `ok` set. -/
theorem statementOf_output (L : Layout) (p : FStmt) (sIn sOut : MSt) (hwf : p.WF L)
    (hb : p.BoundsWord) (j : Fin (nPorts L)) :
    (regionOutputCells (fragRegion L p) j).map
        (fun c => statementOf L p sIn sOut c.1 c.2.1 c.2.2) =
      wordHalves (encode L (accepted sOut) j) :=
  regionStatement_outputCells _ (fragRegion_isWord L p hwf hb) _ _ j

/-- The input cells of an entry statement hold the halves of input port word `i`. -/
theorem panStatement_input (L : Layout) (body : Proc.Stmt) (sIn sOut : Proc.St)
    (hwf : body.WF L []) (hb : body.BoundsWord) (i : Fin (Proc.nPortsP L)) :
    (regionInputCells (Proc.entryRegion L body) i).map
        (fun c => Proc.panStatement L body sIn sOut c.1 c.2.1 c.2.2) =
      wordHalves (Proc.encodeP L sIn i) :=
  regionStatement_inputCells _ (Proc.entryRegion_isWord L body hwf hb) _ _ i

/-- The output cells of an entry statement hold the halves of output port word `j`. -/
theorem panStatement_output (L : Layout) (body : Proc.Stmt) (sIn sOut : Proc.St)
    (hwf : body.WF L []) (hb : body.BoundsWord) (j : Fin (Proc.nPortsP L)) :
    (regionOutputCells (Proc.entryRegion L body) j).map
        (fun c => Proc.panStatement L body sIn sOut c.1 c.2.1 c.2.2) =
      wordHalves (Proc.encodeP L sOut j) :=
  regionStatement_outputCells _ (Proc.entryRegion_isWord L body hwf hb) _ _ j

end PanZk.Compile
