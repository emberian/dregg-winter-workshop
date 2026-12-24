-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSound
import Dreggference.Evm.DreggFiVault
import Dsig.Emit.TurboShake
import Dsig.Verifier.SlabStatement
import PanZk.Pool.Pool5JoinSplitEvmPorts
import Dsig.Tactics.StdAxioms

/-!
Compute the 528-byte slab statement for JSP2 (66 little-endian words, Lean
`Dsig.Verifier.SlabStatement.statementWords`) from the vault's two digests
and a candidate envelope (11 ABI words followed by the pinned Quarter wire).
Each runtime pins a single wire tag and ZKU1 profile. Both consume the
same public relation. Transcript consumers must separately pin the domain.
Checks the descriptor's hash, amount/address widths and opening header.

The descriptor is the emitted one: `emitKey` hashes the bytes
`Pool5JoinSplitEvm.Ports.encodeQuarter` writes for the prover, and every runtime
is a function of that `Key`. No circuit hash is written down here, so a changed
circuit changes the runtime with it.
This is a transcript input, with no proof acceptance or receipt selector.
-/
namespace Dreggference.Evm.Jsp2Statement

set_option autoImplicit false
open Dreggference.Evm EvmDsl

/-- Bytes of the JSP2 descriptor before its SLBC: the tag and 25 `u32` addresses a state, five states
a full permutation and three a TurboSHAKE one. -/
def portBytes : Nat := 
  4 + 100 * (5 * PanZk.Pool.Pool5JoinSplitEvm.Ports.kCount + 3 * PanZk.Pool.Pool5JoinSplitEvm.evmJsTsSlots)

/-- What a runtime knows of the circuit: the hash of its descriptor, which the statement's context
carries, and the digest of its SLBC, which the statement's head carries. -/
structure Key where
  vk : Nat
  circuit : List UInt8

/-- The key of a descriptor: Keccak-256 of all of it (Rust `Relation::digest`), and 50 bytes of
TurboSHAKE256 of its SLBC in the gate table's domain (Rust `LoadedSlabCircuit::digest50`). -/
def keyOf (descriptor : ByteArray) : Key where
  vk := bytesToNatBE (keccak256Bytes descriptor.data.toList)
  circuit := Dsig.Emit.turboShake256List (descriptor.extract portBytes descriptor.size).data.toList 0x22 50

/-- The key of the circuit the prover loads. -/
def emitKey : IO Key := do
  let descriptor ← PanZk.Pool.Pool5JoinSplitEvm.Ports.encodeQuarter
  unless (descriptor.extract portBytes (portBytes + 4)).data == "SLBC".toUTF8.data do
    throw (IO.userError s!"no SLBC at byte {portBytes} of the JSP2 descriptor")
  return keyOf descriptor

/-- Bytes of a Quarter wire before its opening: the tag, 18 counts, and the hidden messages of the word
rows, the wiring and the permutations, 40 bytes each. -/
def prefixBytes : Nat := 8 + 18 * 8 + 40 * (93 + 40 + 399)

/-- Bytes of a Quarter opening beside its fibers and siblings. -/
def openingBytes : Nat := 16240

/-- The longest Quarter wire: 58 distinct queries of 59 words and 644 siblings. -/
def maxWire : Nat := prefixBytes + openingBytes + 58 * 472 + 644 * 48

/-- The statement up to its public words: 13 words (`SlabStatement.statementWords_pub`). -/
def head (k : Key) : List UInt8 :=
  Dsig.Verifier.SlabStatement.wordsBytes
    ((Dsig.Verifier.SlabStatement.statementWords k.circuit (List.replicate 44 0) (List.replicate 64 0)).take 13)

private def atCd (i : Nat) := eCalldataLoad (pushNat i)
private def check (cond : EvmStmt) := require cond "InvalidStatement()"
private def put (atByte n : Nat) := mstore (pushNat (4096 + atByte)) (pushNat n)

theorem head_length (k : Key) (h : k.circuit.length = 50) : (head k).length = 104 := by
  have w : ∀ ws : List UInt64, (Dsig.Verifier.SlabStatement.wordsBytes ws).length = 8 * ws.length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      simp only [Dsig.Verifier.SlabStatement.wordsBytes, List.flatMap_cons, List.length_append,
        List.length_cons] at ih ⊢
      rw [ih]
      simp only [Dsig.Verifier.SlabStatement.wordBytes, List.length_map, List.length_range]
      omega
  rw [head, w, List.length_take, Dsig.Verifier.SlabStatement.statementWords, List.length_append,
    Dsig.Verifier.SlabStatement.tagWords_length, Dsig.Verifier.SlabStatement.stmtWords_length,
    Dsig.Verifier.SlabStatement.digestWords_length _ h, List.length_replicate]
  omega

/-- `bs` from `atByte` on, a 32-byte word at a time, the last one padded with zeros. -/
private def putBytes (atByte : Nat) (bs : List UInt8) : EvmStmt :=
  seqList ((List.range ((bs.length + 31) / 32)).map fun i =>
    put (atByte + 32 * i) (bytesToNatBE ((List.range 32).map fun j => bs.getD (32 * i + j) 0)))

private def statement (k : Key) (everyday row : Bool) : EvmStmt :=
  let tag := if row then
      (if everyday then 0x4a53504552343200 else 0x4a53505152353600)
    else if everyday then 0x4a53504500000000 else 0x4a53505100000000
  -- BinZkProfile::id is 0 for Everyday80 and 1 for Standard128.
  let header := if everyday then 0x5a4b5531000000000000000000000000 else 0x5a4b5531000000000100000000000000
  let len := atCd 100
  let pub := 132
  let wire := pub + 352
  let opening := wire + prefixBytes
  seqList [
    check (eIsZero eCallvalue),
    check (eEq (atCd 4) (pushNat k.vk)),
    check (eEq (atCd 68) (pushNat 96)),
    -- RowPrefix needs only the hidden messages and claim batch.
    check (eGe len (pushNat (352 + prefixBytes + (if row then 1720 else openingBytes)))),
    check (eLe len (pushNat (352 + maxWire))),
    check (eIsZero (eMod len (pushNat 8))),
    check (eLe (eAdd (pushNat pub) len) eCalldataSize),
    check (eIsZero (eShr (atCd (pub + 256)) (pushNat 128))),
    check (eIsZero (eShr (atCd (pub + 288)) (pushNat 160))),
    check (eEq (atCd 36) (eSpendStatementsRoot (atCd pub) (pub + 32))),
    check (eEq (eShr (atCd wire) (pushNat 192)) (pushNat tag)),
    check (eEq (eShr (atCd opening) (pushNat 128)) (pushNat header)),
    -- The public words overwrite the padding of the head's last word.
    putBytes 0 (head k),
    calldataCopy (pushNat (4096 + 104)) (pushNat pub) (pushNat 352),
    put 456 (64 * 2^248), -- le64(64), the context's byte count
    calldataCopy (pushNat (4096 + 464)) (pushNat 4) (pushNat 64),
    pushNat 528, pushNat 4096, .halt .returnOp]

private def forProfile (k : Key) (everyday : Bool) (row : Bool := false) : EvmProg := {
  fns := #[]
  main := selectorDispatch [("jsp2Statement(bytes32,bytes32,bytes)", statement k everyday row)] (revertErr "InvalidStatement()")
}

def prog (k : Key) : EvmProg := forProfile k false false
def everydayProg (k : Key) : EvmProg := forProfile k true false
def rowProg (k : Key) (everyday : Bool) : EvmProg := forProfile k everyday true

theorem prog_refines (k : Key) (code : ByteArray) (hComp : (prog k).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((prog k).eval ctx s) :=
  evmCompile_sound_jaune_exit (prog k) code hComp ctx hCode s hEmpty

#assert_std_axioms prog_refines

theorem everydayProg_refines (k : Key) (code : ByteArray) (hComp : (everydayProg k).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((everydayProg k).eval ctx s) :=
  evmCompile_sound_jaune_exit (everydayProg k) code hComp ctx hCode s hEmpty

#assert_std_axioms everydayProg_refines

theorem rowProg_refines (k : Key) (everyday : Bool) (code : ByteArray) (hComp : (rowProg k everyday).compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) ((rowProg k everyday).eval ctx s) :=
  evmCompile_sound_jaune_exit (rowProg k everyday) code hComp ctx hCode s hEmpty

#assert_std_axioms rowProg_refines

end Dreggference.Evm.Jsp2Statement
