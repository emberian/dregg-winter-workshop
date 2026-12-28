-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SbpfSystemTransferSound

/-! Exercise the actual region independently of the advice producer.
In the balance tests even the record agrees with the proposed result. -/
namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.SystemCpi.Tests

open PanZk.Zkvm.SbpfWordSem PanZk.Zkvm.SemVmRefine

set_option autoImplicit false

private def terms (x y a b n : Word) :=
  [11#64,12#64,13#64,14#64,21#64,22#64,23#64,24#64,x,y,a,b,n]

private def cs := terms 5000000000#64 2000#64 705032211#64 4294969789#64 4294967789#64

private def accepts (args : List Word) (tape : List CallRecord) : Bool :=
  let cells := tapeCells tape
  -- First read the position, then check the entire record including cell zero.
  let replies := (cells.take 1 ++ cells).map fun (x,y) => [x,y]
  let x := evalSrc (region 41) 100#64 (BitVec.ofNat 64 cells.length) 1#64 args replies
  x.status == 0#64 && x.ret == get args 12 && x.log.length == replies.length

private def paid (args : List Word) := accepts args [record args 46#64]
private def good := record cs 46#64

#guard paid cs
#guard !paid (cs.set 10 705032212#64)
#guard !paid (cs.set 11 4294969790#64)
#guard !paid (terms 5#64 0#64 (~~~0#64) 6#64 6#64)
#guard !paid (terms 10#64 (~~~0#64) 9#64 0#64 1#64)
#guard !paid (terms 5#64 0#64 5#64 0#64 0#64)
#guard !accepts cs []
#guard !accepts cs [good, good]
#guard !accepts cs [{ good with hash := 0xd7449092#32 }]
#guard !accepts cs [{ good with args := good.args.set 4 1#64 }]
#guard !accepts cs [{ good with reads := good.reads.drop 1 }]
#guard !accepts cs [{ good with writes := good.writes.reverse }]
#guard !accepts cs [{ good with units := 1095#64 }]
#guard !accepts cs [{ good with r0 := 1#64 }]
#guard !accepts cs [record (cs.set 4 42#64) 46#64]
#guard !accepts cs [record (cs.set 12 493#64) 46#64]
#guard accepts cs [record cs 198904#64]
#guard !accepts cs [record cs 198905#64]

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.SystemCpi.Tests
