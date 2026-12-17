-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.ExitFieldBench
import Dreggference.Evm.ExitSignPair
import Dreggference.Evm.ExitVault
import Dreggference.Evm.P3Products
import Dreggference.Evm.QuoteTestToken
import Dreggference.Evm.ReceiptParts
import Dreggference.Evm.RowFold
import Dreggference.Evm.WhirKeccakVerifier

/-!
# `emit-evm-probes`: measurement kernels outside the deployed artifact set

`lake exe emit-evm-probes <outDir>` writes `<name>.bin` (runtime) and `<name>.init.bin`
(creation code from `wrapCreationBytecode`) for each EVM program below. None of these is a
deployed DreggFi contract and none is pinned under `../evm/artifacts`. Each program taken from
another module carries that module's `prog_refines` theorem for `EvmProg.compile`;
`productBench`, `whirProbe` and `whirShiftProbe` are defined here and have none.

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
* `RowFold.byteProg`: the byte-table variant of the row fold page.
* `productBench`: the GF320 product and accumulated-dot loops over 320-byte calldata
  operands, with the `BinPcsTerminal` kernels as baseline and the `RowProduct` kernels,
  including its direct dot.
* `whirProbe` and `whirShiftProbe`: standalone WHIR kernels (prepared fold products, leaf
  and extension loads, the 3,2,3 shift blocks of `n16_qrom128`) on test inputs of the stated
  sizes. Boundary values here never occur in real opening vectors.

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

section
open EvmDsl Zku1

def productBench (fns : Array EvmFn) (dot direct : Bool) : EvmProg :=
  let cursor := eMload (pushNat 0x3000)
  let half (x : EvmStmt) := eShr x (pushNat 1)
  let size := pushNat 160
  let out := pushNat 0x4000
  let step := if direct then RowProduct.dotTerm
    else if dot then seqList (BinPcsTerminal.packedConvolution true)
    else seqList [.callFn fnExtMul, mcopy (eAdd out (half cursor)) (pushNat mER) size]
  let reduce := if direct then RowProduct.dotFinish else seqList BinPcsTerminal.packedReduction
  let finish := if dot then seqList [reduce,
    size, pushNat mER, .halt .returnOp]
    else seqList [half eCalldataSize, out, .halt .returnOp]
  { fns := fns
    main := seqList [
      .callFn fnInit, mstore (pushNat 0x3000) (pushNat 0),
      if direct then RowProduct.dotInit else seqList [],
      whileDo (eLt cursor eCalldataSize) (seqList [
        calldataCopy (pushNat mEA) cursor (pushNat 320), step,
        mstore (pushNat 0x3000) (eAdd cursor (pushNat 320))]),
      finish] }
end

section
open WhirKeccak EvmDsl

def whirProbe : EvmProg := {
  fns := #[preparedProduct 0, preparedProduct 1, preparedProduct 2, fLoadLeaf, fLoadExt]
  main := ifThenElse (eEq eCalldataSize (c 640)) (seqList [
    calldataCopy (c RALL) (c 0) (c 480),
    calldataCopy (c T1) (c 480) (c 160),
    sv vRPTR (c RALL), sv vK (c 3), prepareFold,
    seqList ((List.range 3).map fun level => seqList [
      xCopy (c EB) (c T1), .callFn level,
      xCopy (c (FB+160*level)) (c EC)]),
    c 480, c FB, .halt .returnOp]) (seqList [
    sv vSRC (c 0), sv vDST (c FB), sv vLBV (c 32),
    ifThenElse (eEq eCalldataSize (c 32))
      (seqList [.callFn 3, c 128, c FB, .halt .returnOp])
      (seqList [.callFn 4, c 160, c FB, .halt .returnOp])])
}

def whirShiftProbe : EvmProg := {
  fns := whirKeccakProg.fns.extract 0 15
  main := seqList [
    -- A single table covers the 3,2,3 shift blocks of n16_qrom128.
    st RT (c 4), st (RT+256) (c 3), st (RT+512) (c 2), st (RT+768) (c 3),
    sv vNR (c 4), sv vRN (c 12),
    calldataCopy (c RALL) (c 0) (c 1920), shiftBlocks,
    sv vY (eCalldataLoad (c 1920)), sv vE (eCalldataLoad (c 1952)),
    xOne (c ACC), applyShiftBlocks, st (ACC+160) (gv vY),
    c 192, c ACC, .halt .returnOp]
}
end

def probes : List (String × EvmProg) :=
  [("ExitFieldBenchCubic", ExitFieldBench.prog true),
   ("ExitFieldBenchQuintic", ExitFieldBench.prog false),
   ("ExitSignPair19", ExitSignPair.prog 19 anvilFirstCreate),
   ("ExitSignPair20", ExitSignPair.prog 20 anvilFirstCreate),
   ("ExitVault", ExitVault.prog exitAir exitPcs),
   ("QuoteTestToken", QuoteTestToken.prog),
   ("ReceiptParts", ReceiptParts.prog),
   ("RowTower", RowTower.program),
   ("P3Products", P3Products.prog RowTower.forward RowTower.back false),
   ("RowFoldByte", RowFold.byteProg),
   ("RowProductBaselineProducts", productBench BinPcsTerminal.prog.fns false false),
   ("RowProductBaselineDot", productBench BinPcsTerminal.prog.fns true false),
   ("RowProductRowProducts", productBench RowProduct.fns false false),
   ("RowProductRowDot", productBench RowProduct.fns true false),
   ("RowProductRowDirect", productBench RowProduct.fns true true),
   ("WhirProbe", whirProbe),
   ("WhirShiftProbe", whirShiftProbe)]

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
