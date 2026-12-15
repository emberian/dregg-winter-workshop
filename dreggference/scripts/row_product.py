"""Differential Forge checks for the row GF320 product and accumulated dot.

Run after building Dreggference.Evm.RowProduct. The Lean harnesses emit
into a temporary directory and use the same calldata, input loads and
output format for each kernel. Gas includes the external call and copies.
"""
from functools import reduce
from operator import xor
from pathlib import Path
from random import Random
from shutil import copy
from subprocess import run
from tempfile import TemporaryDirectory
import os

from row_word import mul

ROOT = Path(__file__).resolve().parents[1]

HARNESS = """
import Dreggference.Evm.RowProduct
open Dreggference.Evm EvmDsl Zku1

def harness (fns : Array EvmFn) (dot direct : Bool) : EvmProg :=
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

def main (args : List String) : IO Unit := do
  let dest : System.FilePath := args.head!
  for (name,fns) in [("baseline", BinPcsTerminal.prog.fns), ("row", RowProduct.fns)] do
    let modes := if name == "row" then ["products","dot","direct"] else ["products","dot"]
    for kind in modes do
      let prog := harness fns (kind != "products") (kind == "direct")
      match prog.compile with
      | .error err => throw (IO.userError err)
      | .ok code =>
        IO.FS.writeBinFile (dest / s!"{name}-{kind}.bin") code
        IO.println s!"{name}-{kind}: {code.size} bytes, peak stack {progMaxStackDepth prog}"
"""

CHECK = """
// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
interface Vm {
    function readFileBinary(string calldata) external view returns (bytes memory);
    function etch(address, bytes calldata) external;
}
contract RowProductTest {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string name, uint gasPerTerm);
    function check(string memory name, string memory kind) private {
        address target = address(0x9000);
        vm.etch(target,vm.readFileBinary(string.concat("artifacts/",name,"-",kind,".bin")));
        bytes memory pairs = vm.readFileBinary("artifacts/pairs");
        uint start = gasleft();
        (bool ok,bytes memory out) = target.staticcall(pairs);
        uint used = start-gasleft();
        emit log_named_uint(name,used/(pairs.length/320));
        require(ok && keccak256(out)==keccak256(vm.readFileBinary(string.concat("artifacts/",kind))));
    }
    // Separate test transactions give identical initial caller memory costs.
    function testProductsBaseline() public { check("baseline","products"); }
    function testProductsRow() public { check("row","products"); }
    function testDotBaseline() public { check("baseline","dot"); }
    function testDotRow() public { check("row","dot"); }
    function testDirectRow() public { check("row","direct"); }
}
"""


def encode(value):
    return b''.join(((value >> shift) & ((1 << 64)-1)).to_bytes(32, 'big')
                    for shift in range(0, 320, 64))


def write_vectors(dest):
    # Include the all-ones nibble carry case and every pair of Y basis
    # elements so a wrong reduced diagonal cannot hide behind dot cancellation.
    dense = (1 << 320)-1
    edge = [0, 1, dense, dense//15, dense ^ 1, 15, dense//3, 1 << 319, 1 << 63]
    pairs = [(a,b) for a in edge for b in edge]
    pairs.extend((1 << (64*i), 1 << (64*j)) for i in range(5) for j in range(5))
    rng = Random(192)
    pairs.extend((rng.getrandbits(320), rng.getrandbits(320)) for _ in range(512-len(pairs)))
    answers = [mul(a,b) for a,b in pairs]
    (dest/'pairs').write_bytes(b''.join(encode(a)+encode(b) for a,b in pairs))
    (dest/'products').write_bytes(b''.join(map(encode, answers)))
    for name in ['dot', 'direct']:
        (dest/name).write_bytes(encode(reduce(xor, answers)))


if __name__ == '__main__':
    with TemporaryDirectory() as directory:
        root = Path(directory)
        for folder in ['artifacts', 'test', 'src']:
            (root/folder).mkdir()
        copy(ROOT/'evm/foundry.toml', root)
        write_vectors(root/'artifacts')
        script = root/'RowProductBench.lean'
        script.write_text(HARNESS)
        run(['lake', 'env', 'lean', '--run', script, root/'artifacts'], cwd=ROOT/'lean',
            env=dict(os.environ, LEAN_NUM_THREADS='2'), check=True)
        (root/'test/RowProduct.t.sol').write_text(CHECK)
        run(['forge', 'test', '--offline', '-j2', '--use', '0.8.30', '-vv'], cwd=root, check=True)
