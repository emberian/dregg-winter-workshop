-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockStateEmit

/-! The entry point of `emit-evm-block-state` (`Dreggference.Evm.BlockStateEmit.run`), in its own module so
that other emitters import what it runs. -/

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--receive", path] => Dreggference.Evm.BlockStateEmit.receiveFile path
  | [dir] => Dreggference.Evm.BlockStateEmit.run dir none none
  | [dir, out] => Dreggference.Evm.BlockStateEmit.run dir (some out) none
  | [dir, out, k] => Dreggference.Evm.BlockStateEmit.run dir (some out) (some k.toNat!)
  | _ => IO.eprintln "usage: emit-evm-block-state <recording dir> [<outDir> [<accounts>]] | --receive <block_state.key>"; return 2
