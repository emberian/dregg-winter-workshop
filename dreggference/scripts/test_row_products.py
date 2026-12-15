"""Differentially test both GF320 kernels used by the Osaka quotient."""

from pathlib import Path
from random import Random
from shutil import copy
from subprocess import run
from tempfile import TemporaryDirectory

from native_basis import ZERO, add, product
from quotient_full import arithmetic
from tower_fold import EVM


def expanded(value):
    def spread(x):
        return sum(((x >> i) & 1) << (8*i) for i in range(32)).to_bytes(32, 'big')
    return b''.join(spread(x) for plane in (value,
        [x >> 32 for x in value], [x ^ (x >> 32) for x in value]) for x in plane)


def vectors():
    # Every pair of basis elements over GF32, including the Y^5 and t^2 folds.
    basis = [tuple((1 << k) if j == i else 0 for j in range(5))
             for i in range(5) for k in (0, 32)]
    for a in basis:
        for b in basis:
            yield a, b, ZERO
    rng = Random(429)
    for _ in range(64):
        yield [tuple(rng.getrandbits(64) for _ in range(5)) for _ in range(3)]


def test_row_products():
    data = b''.join(expanded(a)+expanded(b)+expanded(c)+expanded(add(product(a,b),c))
                    for a,b,c in vectors())
    contract = f"""
// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
interface Vm {{function readFileBinary(string calldata) external view returns(bytes memory);}}
contract RowProducts {{
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    function testProducts() public view {{
        bytes memory data = vm.readFileBinary("test/fixtures/products.bin");
        assembly ("memory-safe") {{
            {arithmetic(row=True)}
            let tmp := mload(0x40)
            let mat := add(tmp,480)
            let ptr := add(data,32)
            let limit := add(ptr,mload(data))
            for {{}} lt(ptr,limit) {{ptr := add(ptr,1920)}} {{
                let rhs := add(ptr,480)
                let plus := add(ptr,960)
                let want := keccak256(add(ptr,1440),480)
                let saved := add(mat,1440)
                mcopy(saved,plus,480)
                prepare(rhs,mat)
                // Both in-place schedules occur in the quotient.
                madd(plus,ptr,rhs,plus,tmp)
                if iszero(eq(keccak256(plus,480),want)) {{revert(0,0)}}
                maddPrepared(ptr,ptr,mat,saved,tmp)
                if iszero(eq(keccak256(ptr,480),want)) {{revert(0,0)}}
            }}
        }}
    }}
}}
"""
    with TemporaryDirectory() as directory:
        root = Path(directory)
        (root/'test/fixtures').mkdir(parents=True)
        (root/'src').mkdir()
        copy(EVM/'foundry.toml', root)
        (root/'test/fixtures/products.bin').write_bytes(data)
        (root/'test/RowProducts.t.sol').write_text(contract)
        run(['forge','test','-j2','--offline','--use','0.8.30','-vv'],cwd=root,check=True)


if __name__ == '__main__':
    test_row_products()
