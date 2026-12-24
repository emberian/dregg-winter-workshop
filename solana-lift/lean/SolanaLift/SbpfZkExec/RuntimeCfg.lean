-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.SbpfZkExec.Rel
import Dsig.Tactics.StdAxioms

/-!
# The runtime's memory layout is one the refinement is proved for

The refinement of the word machine to the reference machine assumes `CfgOk` of a configuration. The layout
that a program runs under on Solana (`SbpfLayout::for_version` in `sbpf_zk_exec.rs`) satisfies it, whatever
the version, with gaps in the stack or without.
-/

namespace SolanaLift.SbpfZkExec

open PanZk.Zkvm

set_option autoImplicit false

/-- A stack of 64 frames of 4,096 bytes, and the read-only data at `2 ^ 32`, or at zero for version 3. -/
def runtimeCfg (v : SbpfWordSem.Version) (gaps : Bool) (slots text ro heap input budget : Word) : SbpfWordSem.Cfg where
  ver := v
  numSlots := slots
  textVaddr := text
  gaps := gaps
  roVaddr := match v with | .v3 => 0#64 | _ => 0x100000000#64
  roLen := ro
  stackLen := 0x40000#64
  heapLen := heap
  inputLen := input
  budget := budget

/-- The refinement's assumption on a configuration holds of the runtime's, for a program of fewer than `2 ^ 32`
slots whose read-only data, heap and input each fit the 4 GiB window they have. -/
theorem runtimeCfg_ok (v : SbpfWordSem.Version) (gaps : Bool) {slots ro heap input budget : Word} (text : Word)
    (hs : slots.toNat < 2 ^ 32) (hr : ro.toNat ≤ 2 ^ 32) (hh : heap.toNat ≤ 2 ^ 32) (hi : input.toNat ≤ 2 ^ 32)
    (hb : budget.toNat < 2 ^ 63) : CfgOk (runtimeCfg v gaps slots text ro heap input budget) where
  numSlots := hs
  budget := hb
  stack := by
    show (if gaps then 2 else 1) * (0x40000#64).toNat ≤ 2 ^ 32
    cases gaps <;> decide
  stack_frames := fun _ => by
    show (0x40000#64).toNat % SbpfWordSem.frameSize = 0
    decide
  heap := hh
  input := hi
  ro := by
    have : SbpfWordSem.stackBase.toNat = 0x200000000 := by decide
    cases v <;> simp only [runtimeCfg, this, BitVec.toNat_ofNat] <;> omega

end SolanaLift.SbpfZkExec

#assert_std_axioms SolanaLift.SbpfZkExec.runtimeCfg_ok
