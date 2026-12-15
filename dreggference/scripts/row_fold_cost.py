"""Synthetic 56 x 32 row contraction, with wire-to-spaced basis conversion."""
from functools import reduce
from pathlib import Path
from random import Random
from shutil import copy
from subprocess import run
from tempfile import TemporaryDirectory

from native_basis import ZERO, add, scale, transport
from tower_fold import EVM, M, MASK, W


def spaced(x):
    return bytes((x >> i) & 1 for i in reversed(range(32)))


def pair(x):
    return spaced(x & MASK) + spaced(x >> 32)


def bench():
    rng = Random(791)
    # Each wire nibble supplies both spaced tower coordinates.
    table = b''.join(pair(transport(n << (4 * j))) for j in range(16) for n in range(16))
    weights = [tuple(rng.getrandbits(64) for _ in range(5)) for _ in range(32)]
    rows = [[rng.getrandbits(64) for _ in range(32)] for _ in range(56)]
    fixture = bytearray()
    for row in rows:
        for word in row:
            fixture.extend(word.to_bytes(8, 'little'))
    for row in rows:
        expected = reduce(add, (scale(w, transport(x)) for w, x in zip(weights, row)), ZERO)
        for x in expected:
            fixture.extend(pair(x))
    for w in weights:
        for x in w:
            fixture.extend(pair(x))

    # Wire little-endian bytes, each with low and high nibble in that order.
    moves = []
    for j in range(16):
        shift = 248 - 8 * (j // 2) + 4 * (j % 2)
        moves.append(f"""{{
          let p := add(add(base,{1024*j}),shl(6,and(shr({shift},word),15)))
          u := xor(u,mload(p))
          v := xor(v,mload(add(p,32)))
        }}""")
    code = f"""
// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
interface Vm {{function readFileBinary(string calldata path) external view returns(bytes memory);}}
contract Rows {{
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string k,uint v);
    function test_rows() public {{
        bytes memory data = vm.readFileBinary("test/fixtures/rows.bin");
        require(contractRows(data));
        data[14335] ^= 0x80;
        require(!contractRows(data));
    }}
    function contractRows(bytes memory data) internal returns(bool ok) {{
        uint start = gasleft();
        bytes memory tab = hex"{table.hex()}";
        assembly ("memory-safe") {{
            function read(base,word) -> u,v {{ {' '.join(moves)} }}
            function acc(d,w,u,v) {{
                let x := mload(w)
                let y := mload(add(w,32))
                let p := mulmod(x,u,{M})
                let q := and(mulmod(y,v,{M}),{W})
                mstore(d,xor(mload(d),xor(p,mulmod(q,{hex(1<<200)},{M}))))
                mstore(add(d,32),xor(mload(add(d,32)),xor(p,mulmod(xor(x,y),xor(u,v),{M}))))
            }}
            let base := add(tab,32)
            let work := mload(0x40)
            let src := add(data,32)
            let end := add(src,14336)
            let expected := end
            let weights := add(end,17920)
            ok := 1
            for {{}} lt(src,end) {{}} {{
                calldatacopy(work,calldatasize(),320)
                for {{let w := weights}} lt(w,add(weights,10240)) {{w := add(w,320)}} {{
                    let u,v := read(base,mload(src))
                    src := add(src,8)
                    {' '.join(f'acc(add(work,{i}),add(w,{i}),u,v)' for i in range(0,320,64))}
                }}
                for {{let j := 0}} lt(j,320) {{j := add(j,32)}} {{
                    ok := and(ok,eq(and(mload(add(work,j)),{W}),mload(expected)))
                    expected := add(expected,32)
                }}
            }}
        }}
        emit log_named_uint("conversion + 56 row contractions + comparisons",start-gasleft());
    }}
}}
"""
    run_fixture(code, fixture)


def run_fixture(code, fixture):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / 'test/fixtures').mkdir(parents=True)
        (root / 'src').mkdir()
        copy(EVM / 'foundry.toml', root)
        (root / 'test/fixtures/rows.bin').write_bytes(fixture)
        (root / 'test/Rows.t.sol').write_text(code)
        run(['forge', 'test', '--offline', '--use', '0.8.30', '-vv'], cwd=root, check=True)


if __name__ == '__main__':
    bench()
