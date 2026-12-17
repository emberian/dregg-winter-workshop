-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3S03Graph

/-!
# The S03 gate forms as the prover expands them

`dreggference-p3` regenerates the round, copy and statement gates from the
pinned graph in `Plan::forms`. This file fixes one serialization of every side
of every nonzero gate of `P3S03Graph.gates`, in gate order, and compares its
Keccak-256 digest with `P3S03Forms.keccak`, the file the crate's
`forms_are_the_lean_gates` test recomputes from `Plan::forms`. Equal digests mean the Rust prover and
verifier expand the same linear forms, term for term, that `P3S03Graph.valid`
is about.

Each side is the gate index and side number, the constant, the term count and
the terms: `u32 u8 u64 u8 (u32 u8 u8)*`, little-endian. The statement is the
44 words 1, 2, ..., 44.
-/
namespace Dreggference.Evm.P3S03Forms
set_option autoImplicit false
open Dsig.Compiler.SlabCircuit Dreggference.Evm.P3S03Graph
open Dsig.Emit.MlDsa (keccakF)

def side (gate tag : Nat) (buf : ByteArray) (l : SlabLin) : ByteArray :=
  l.terms.foldl (fun acc t => ((pushU32LE acc t.1).push t.2.toPair.1).push t.2.toPair.2)
    ((pushU64LE ((pushU32LE buf gate).push (UInt8.ofNat tag)) l.constWord).push
      (UInt8.ofNat l.terms.length))

def sample : List (BitVec 64) := (List.range 44).map fun i => BitVec.ofNat 64 (i + 1)

def bytes : ByteArray :=
  (gates sample).foldl (fun acc g => side g.1 2 (side g.1 1 (side g.1 0 acc g.2.a) g.2.b) g.2.c)
    ByteArray.empty

private def lane (b : ByteArray) (at' : Nat) : UInt64 :=
  (List.range 8).foldl (fun acc k => acc ||| ((b.get! (at' + k)).toUInt64 <<< (8 * k).toUInt64)) 0

/-- Keccak-256 with the original `0x01` padding, as `p3_keccak` computes it. -/
def keccak256 (msg : ByteArray) : ByteArray := Id.run do
  let rate := 136
  let pad := rate - msg.size % rate
  let mut m := msg
  for k in [0:pad] do
    m := m.push ((if k = 0 then 0x01 else 0x00) ||| (if k + 1 = pad then 0x80 else 0x00))
  let mut st : Array UInt64 := Array.replicate 25 0
  for blk in [0:m.size / rate] do
    for j in [0:17] do
      st := st.set! j (st[j]! ^^^ lane m (rate * blk + 8 * j))
    st := keccakF st
  let mut out := ByteArray.empty
  for j in [0:4] do
    for k in [0:8] do
      out := out.push (st[j]! >>> (8 * k).toUInt64).toUInt8
  return out

def digest : ByteArray := keccak256 bytes

open Lean Elab Command in
/-- Compare `digest` with the file the crate's test checks `Plan::forms` against. -/
elab "#assert_pinned_forms " path:str : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let pinned ← IO.FS.readBinFile (dir / path.getString)
  let (empty, got) ← liftTermElabM <| unsafe do
    let empty ← Meta.evalExpr ByteArray (mkConst ``ByteArray)
      (mkApp (mkConst ``keccak256) (mkConst ``ByteArray.empty))
    let got ← Meta.evalExpr ByteArray (mkConst ``ByteArray) (mkConst ``digest)
    pure (empty, got)
  -- Keccak-256 of the empty string.
  unless empty.data.toList.take 4 == [0xc5, 0xd2, 0x46, 0x01] do
    throwError "keccak256 is not Keccak-256"
  unless got.data == pinned.data do
    throwError "the S03 gate forms hash to {got.data} and the pinned file holds {pinned.data}"

/-- The S03 key of a graph file, `dreggference_p3::transfer_key`: Keccak-256 of
the tag `DWWP3S03`, role 3, the profile label, the log inverse rate 8 and the
file's bytes (`p3_key::preimage`). The S03 router and AIR are linked to it. -/
def keyOf (graph : ByteArray) : ByteArray :=
  keccak256 ((("DWWP3S03".toUTF8.push 3) ++
    "Pool5/Poly64-192/Keccak256/23/104/4/2/4/ood1/pow0/salt8/fold6/".toUTF8).push 8 ++ graph)

/-- The S03 key of the graph Lean compiles. -/
def key : ByteArray := keyOf encode

open Lean Elab Command in
/-- Compare `keyOf` of the pinned graph file with the pinned key file, which the
crate's build compares with the key it computes from the same graph file. With
`#assert_pinned_graph` the key is that of `encode`. -/
elab "#assert_pinned_key " path:str graph:str : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let pinned ← IO.FS.readBinFile (dir / path.getString)
  let file ← IO.FS.readBinFile (dir / graph.getString)
  let f ← liftTermElabM <| unsafe Meta.evalExpr (ByteArray → ByteArray)
    (mkForall `graph .default (mkConst ``ByteArray) (mkConst ``ByteArray)) (mkConst ``keyOf)
  let got := f file
  unless got.data == pinned.data do
    throwError "the S03 key of {graph.getString} is {got.data} and the pinned file holds {pinned.data}"

end Dreggference.Evm.P3S03Forms
