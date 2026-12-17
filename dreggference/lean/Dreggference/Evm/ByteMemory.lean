-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymTrace
import Dsig.Tactics.StdAxioms

/-!
# Byte-level memory on bytes written down

`demo` is a short program that uses every memory instruction at offsets that are not word
aligned: an `MSTORE8` into a written word, an `MLOAD` across it and the zero memory after it,
`CALLDATACOPY` of all the call data, `CODECOPY`, `MCOPY` of overlapping ranges, `KECCAK256` of an
odd range and `RETURN` of 256 bytes from offset 1. `exec` lifts it whole for 36 bytes of call
data at a fork with `MCOPY`, and `demo_run` states, for every call context running those bytes,
with any call data of that length, world and gas, that `Jaune.Frame.run` is the lifted tree. The
`#guard`s compare the tree's run with Jaune's on a frame written down, output for output.

The EIP-1167 minimal proxy (`proxy`) copies all its call data to memory at offsets it reads with
`RETURNDATASIZE`; `trace` lifts it to its `DELEGATECALL`.
-/

namespace Dreggference.Evm.ByteMemory
open Jaune Dreggference.Evm.Sym
set_option autoImplicit false

/-- The program: word `0x0102…20` at 0; byte `0xab` at 5; the word at 3 stored at `0x40`; the
call data at `0x61`; ten code bytes at `0xa0`; seven bytes from 1 moved to `0xc3`; the digest of
`[2, 0xc7)` at `0xe0`; return `[1, 0x101)`. -/
def demoBytes : List UInt8 :=
  [0x7f] ++ (List.range 32).map (fun i => UInt8.ofNat (i + 1)) ++
  [0x60, 0x00, 0x52,
   0x60, 0xab, 0x60, 0x05, 0x53,
   0x60, 0x03, 0x51,
   0x60, 0x40, 0x52,
   0x36, 0x60, 0x00, 0x60, 0x61, 0x37,
   0x60, 0x0a, 0x60, 0x00, 0x60, 0xa0, 0x39,
   0x60, 0x07, 0x60, 0x01, 0x60, 0xc3, 0x5e,
   0x60, 0xc5, 0x60, 0x02, 0x20,
   0x60, 0xe0, 0x52,
   0x61, 0x01, 0x00, 0x60, 0x01, 0xf3]

def demoCode : ByteArray := ⟨⟨demoBytes⟩⟩

def demoTable : Code := Code.ofBytes 7 demoBytes

theorem demoBytes_length : demoBytes.length = 81 := by decide

theorem demo_reads : Reads demoCode demoTable.getOp demoTable.jumpOk :=
  ⟨Code.getOp_eq 7 demoBytes (by rw [demoBytes_length]; decide),
   Code.jumpable 7 demoBytes (by rw [demoBytes_length]; decide)⟩

def demoCfg : Cfg := { features := [.mcopy], cdsize := some 36, code := some demoTable }

def demoTree : Tree := (exec demoCfg demoTable.getOp demoTable.jumpOk 100 .entry).toOption.getD .invalid

set_option maxRecDepth 100000 in
theorem demo_lifted : Lifted (exec demoCfg demoTable.getOp demoTable.jumpOk 100 .entry) = true := by
  decide +kernel

theorem demo_lift :
    exec demoCfg demoTable.getOp demoTable.jumpOk 100 .entry = .ok demoTree ∧ demoTree.closed = true := by
  obtain ⟨t, ht, hcl⟩ := Lifted.ok demo_lifted
  unfold demoTree
  rw [ht]
  exact ⟨rfl, hcl⟩

theorem demo_holds (ctx : CallContext) (hcode : ctx.code = demoCode) (hcd : ctx.calldata.length = 36)
    (hmc : ctx.block.rules.opcodes.mcopy = true) : demoCfg.Holds ctx where
  features := fun f hf => by
    simp only [demoCfg, List.mem_singleton] at hf
    subst hf
    exact hmc
  selector := fun _ h => by cases h
  cdsize := fun v hv => by
    cases hv
    rw [hcd]
  code := fun c hc => by
    cases hc
    rw [hcode]
    exact Code.bytes_ofBytes 7 demoBytes (by rw [demoBytes_length]; decide)

/-- **The program runs as its lifted tree.** For every call context running `demoBytes` with 36
bytes of call data at a fork with `MCOPY`, with any world, caller, value and gas, and every frame
state at its first instruction, the frame's run is the lifted tree. -/
theorem demo_run (ctx : CallContext) (hcode : ctx.code = demoCode) (hcd : ctx.calldata.length = 36)
    (hmc : ctx.block.rules.opcodes.mcopy = true)
    (s : Frame.State) (hs : s.machine.stack = []) (hm : s.machine.memory = .empty) :
    Res.of (Frame.run ⟨0, ctx, s⟩) = demoTree.run { ctx, store := storeOf ctx s } (strip s) :=
  run_entry demo_lift.1 demo_lift.2 ctx (hcode ▸ demo_reads) (demo_holds ctx hcode hcd hmc) s hs hm

#assert_std_axioms demo_run

/-- The returned data: the bytes of the lifted memory over `[1, 0x101)` and their count. -/
def demoLeaf : Tree → Option (Data × Nat)
  | .charge _ k => demoLeaf k
  | .ret d n => some (d, n)
  | _ => none

-- The return data holds call data, code bytes, a byte of a word and a digest of a byte range.
#guard match demoLeaf demoTree with
  | some (d, 256) => d.size == 256
  | _ => false

/-! ## The tree's run and Jaune's on a frame written down -/

def demoCall : CallContext :=
  { (default : CallContext) with
    calldata := (List.range 36).map (fun i => UInt8.ofNat (0x40 + i)), code := demoCode
    block := { (default : CallContext).block with fork := .cancun } }

def demoFrame : Frame.State :=
  { machine := { stack := [], memory := .empty, gasLeft := 100000, returnData := [] },
    world := { state := ∅, transientStorage := ∅ },
    substate := { logs := [], refund := 0, selfDestructs := ∅, accessedAddresses := ∅,
                  accessedStorageKeys := ∅ },
    trail := { createdAccounts := ∅ } }

def outputOf : Res → Option (Bool × Bytes × Nat)
  | .finished out s => some (true, out, s.machine.gasLeft)
  | .reverted out s => some (false, out, s.machine.gasLeft)
  | _ => none

#guard demoCall.block.rules.opcodes.mcopy
#guard (outputOf (Res.of (Frame.run ⟨0, demoCall, demoFrame⟩))).isSome
#guard outputOf (Res.of (Frame.run ⟨0, demoCall, demoFrame⟩)) ==
  outputOf (demoTree.run { ctx := demoCall, store := storeOf demoCall demoFrame } (strip demoFrame))

/-! ## The EIP-1167 minimal proxy -/

/-- The EIP-1167 runtime, for the implementation `0xbebe…be`. -/
def proxyBytes : List UInt8 :=
  [0x36, 0x3d, 0x3d, 0x37, 0x3d, 0x3d, 0x3d, 0x36, 0x3d, 0x73] ++ List.replicate 20 0xbe ++
  [0x5a, 0xf4, 0x3d, 0x82, 0x80, 0x3e, 0x90, 0x3d, 0x91, 0x60, 0x2b, 0x57, 0xfd, 0x5b, 0xf3]

def proxyTable : Code := Code.ofBytes 6 proxyBytes

def proxyCall : CallContext :=
  { (default : CallContext) with calldata := [0xa9, 0x05, 0x9c, 0xbb, 1, 2, 3], code := ⟨⟨proxyBytes⟩⟩ }

/-- The stack words of one run of the proxy on that call data whose child returns 32 bytes with
status 1 (instruction `n`, position `p`, top first): `CALLDATACOPY` of 7 bytes at instruction 3,
the `DELEGATECALL`'s input range at 11, `RETURNDATACOPY` of 32 bytes at 15, the `JUMPI` to `0x2b`
on status 1 at 20, `RETURN` of 32 bytes at 22; every other word read is zero. -/
def proxySteps : Steps where
  word n p :=
    if n = 3 ∧ p = 2 then 7 else if n = 11 ∧ p = 3 then 7 else if n = 15 ∧ p = 2 then 32
    else if n = 20 ∧ p = 0 then 0x2b else if n = 20 ∧ p = 1 then 1 else if n = 22 ∧ p = 1 then 32
    else 0
  rdsize n := if n = 11 then 32 else 0

set_option maxRecDepth 100000 in
/-- The whole proxy lifts with `trace`: `CALLDATACOPY` of all its call data, the `DELEGATECALL`
(a `call` node), `RETURNDATACOPY` of the call's return data and the `RETURN` on its status. -/
example : (trace {} proxyTable.getOp proxyTable.jumpOk proxySteps 100 .entry).toOption.isSome = true := by
  decide +kernel

-- Along that run the tree has its one `call` node and one branch, `RETURNDATACOPY`'s exceptional
-- halt past the return data's end.
#guard match trace {} proxyTable.getOp proxyTable.jumpOk proxySteps 100 .entry with
  | .ok t => t.census.calls == 1 && t.census.branches == 1
  | .error _ => false

end Dreggference.Evm.ByteMemory
