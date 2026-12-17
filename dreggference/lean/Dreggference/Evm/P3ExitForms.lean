-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3S03Forms
import Dreggference.Evm.P3ExitGraph

/-!
# The ExitP gate forms as the prover expands them

`dreggference-p3` builds the ExitP gates in `p3_private_exit.rs` from
`ExitP.json`: the round gates from each round's source and destination lanes,
the ordinary rows with the statement's projections in place of the slot
constants. This file fixes one serialization of every side of every nonzero
gate of `P3ExitGraph.gates (projections sample)`, in gate-index order, and
compares its Keccak-256 digest with `ExitPForms.keccak`, the file the crate's
`exit_forms_are_the_lean_gates` test recomputes from `Circuit::build`. Equal
digests mean the Rust prover and verifier expand the same linear forms, term
for term, as the Lean graph, including the statement projections.

The encoding is that of `P3S03Forms`: gate index and side number, the
constant, the term count and the terms, `u32 u8 u64 u8 (u32 u8 u8)*`,
little-endian. The statement is the 44 words 1, 2, ..., 44.
-/
namespace Dreggference.Evm.P3ExitForms
set_option autoImplicit false
open Dsig.Compiler.SlabCircuit Dreggference.Evm.P3ExitGraph
open Dreggference.Evm.P3S03Forms (side sample keccak256)

def nonzero (r : SlabAndRow) : Bool :=
  [r.a, r.b, r.c].any fun l => l.constWord != 0#64 || !l.terms.isEmpty

/-- The nonzero gates for the sample statement, by index. -/
def ordered : Array (Nat × SlabAndRow) :=
  (((gates (projections sample)).filter (nonzero ·.2)).toArray).qsort (·.1 < ·.1)

def bytes : ByteArray :=
  ordered.foldl (fun acc g => side g.1 2 (side g.1 1 (side g.1 0 acc g.2.a) g.2.b) g.2.c)
    ByteArray.empty

def digest : ByteArray := keccak256 bytes

open Lean Elab Command in
/-- Compare `digest` with the file the crate's test checks `Circuit::build` against. -/
elab "#assert_pinned_exit_forms " path:str : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let pinned ← IO.FS.readBinFile (dir / path.getString)
  let got ← liftTermElabM <| unsafe
    Meta.evalExpr ByteArray (mkConst ``ByteArray) (mkConst ``digest)
  unless got.data == pinned.data do
    throwError "the ExitP gate forms hash to {got.data} and the pinned file holds {pinned.data}"

end Dreggference.Evm.P3ExitForms
