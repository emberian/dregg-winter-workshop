-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Cfg.Book
import SolanaLift.Cfg.Codec

/-- Register a single ELF. The companion .mosvk contains the static
descriptor and the digest of the complete SBPCFGK1 file. -/
def main (args : List String) : IO Unit := do
  let [elfPath, keyPath] := args | throw (IO.userError "usage: solana-cfg-key ELF KEY")
  let elf ← IO.FS.readBinFile elfPath
  let key ← IO.ofExcept (SolanaLift.Cfg.buildKey elf)
  let some vk := SolanaLift.Cfg.Codec.mosvk? key
    | throw (IO.userError "invalid sBPF CFG key layout")
  IO.FS.writeBinFile keyPath key
  IO.FS.writeBinFile (keyPath ++ ".mosvk") vk
