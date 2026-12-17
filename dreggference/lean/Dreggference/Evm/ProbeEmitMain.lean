-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.ExitFieldBench
import Dreggference.Evm.ExitSignPair
import Dreggference.Evm.ExitVault
import Dreggference.Evm.P3Products
import Dreggference.Evm.QuoteTestToken
import Dreggference.Evm.ReceiptParts

/-!
# `emit-evm-probes`: measurement kernels outside the deployed artifact set

`lake exe emit-evm-probes <outDir>` writes `<name>.bin` (runtime) and `<name>.init.bin`
(creation code from `wrapCreationBytecode`) for each EVM program below. None of these is a
deployed DreggFi contract and none is pinned under `../evm/artifacts`; each carries its own
`prog_refines` theorem for `EvmProg.compile`.

* `ExitFieldBench.prog true` / `false`: repeated Fp61 cubic and quintic extension products.
* `ExitSignPair.prog n whir` for `n` in {19, 20}: the sign-pair decoding sumcheck in front of a
  WHIR verifier at `whir`. The address is the first CREATE of the default Anvil deployer, which
  is where a fresh loopback chain places the verifier deployed first.
* `ExitVault.prog air pcs`: the Exit2 withdrawal vault, linked to the AIR and PCS modules at
  the CREATE addresses of the default Anvil deployer's nonces 10 and 6. A fresh loopback chain
  that deploys vault, ring, transcript, merkle, fold, constraints, pcs, regular, book, ordinary
  and air in that order puts them there.
* `QuoteTestToken.prog`: the local ERC-20 used by two-sided quote rehearsals.
* `ReceiptParts.prog`: one chunk of a delivered receipt part, logged by index and digest.
* `RowTower.program`: one GF320 arithmetic page in the byte-spaced GF32 tower representation.
* `P3Products.prog RowTower.forward RowTower.back false`: the GF320 product reducer over the
  same tower tables.

`emit-evm-probes --row-binary [--wide|--256] <tape>...` instead emits every page of each
`RowBinary` tape into `<tape>.pages/`.
-/

open Dreggference.Evm

namespace Dreggference.Evm.ProbeEmit

/-- First CREATE address of Anvil's default deployer `0xf39f…2266` at nonce 0. -/
def anvilFirstCreate : Nat := 0x5fbdb2315678afecb367f032d93f642f64180aa3

/-- CREATE addresses of the same deployer at nonces 10 (AIR) and 6 (PCS). -/
def exitAir : Nat := 0x610178dA211FEF7D417bC0e6FeD39F05609AD788
def exitPcs : Nat := 0x0165878A594ca255338adfa4d48449f69242Eb8F

def probes : List (String × EvmProg) :=
  [("ExitFieldBenchCubic", ExitFieldBench.prog true),
   ("ExitFieldBenchQuintic", ExitFieldBench.prog false),
   ("ExitSignPair19", ExitSignPair.prog 19 anvilFirstCreate),
   ("ExitSignPair20", ExitSignPair.prog 20 anvilFirstCreate),
   ("ExitVault", ExitVault.prog exitAir exitPcs),
   ("QuoteTestToken", QuoteTestToken.prog),
   ("ReceiptParts", ReceiptParts.prog),
   ("RowTower", RowTower.program),
   ("P3Products", P3Products.prog RowTower.forward RowTower.back false)]

def emitProbe (outDir : System.FilePath) (name : String) (prog : EvmProg) : IO Unit := do
  let code ← match prog.compile with
    | .ok bytes => pure bytes
    | .error e => throw (IO.userError s!"{name}: {e}")
  let init ← IO.ofExcept (wrapCreationBytecode code)
  IO.FS.writeBinFile (outDir / s!"{name}.bin") code
  IO.FS.writeBinFile (outDir / s!"{name}.init.bin") init
  IO.println s!"{name}: {code.size} B runtime"

end Dreggference.Evm.ProbeEmit

open Dreggference.Evm.ProbeEmit in
def main (args : List String) : IO Unit := do
  if let "--row-binary" :: tapes := args then
    return ← RowBinary.emitTapes tapes
  let some dir := args.head? | throw (IO.userError "usage: emit-evm-probes <outDir>")
  IO.FS.createDirAll dir
  for (name, prog) in probes do
    emitProbe dir name prog
