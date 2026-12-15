"""Price the same contractions as row_fold_cost in canonical polynomial basis."""
from functools import reduce
from operator import xor
from random import Random

from native_basis import ZERO, add, scale, transport
from row_fold_cost import run_fixture
from tower_fold import matrices


def fixture():
    inv = matrices()[1]

    def wire(x):
        result = reduce(xor, (v for i, v in enumerate(inv) if x >> i & 1), 0)
        assert transport(result) == x
        return result

    def pack(w):
        lo = sum(wire(v) << (64*i) for i, v in enumerate(w[:4]))
        return lo.to_bytes(32, 'big') + wire(w[4]).to_bytes(32, 'big')

    rng = Random(791)
    weights = [tuple(rng.getrandbits(64) for _ in range(5)) for _ in range(32)]
    rows = [[rng.getrandbits(64) for _ in range(32)] for _ in range(56)]
    data = b''.join(x.to_bytes(8, 'little') for row in rows for x in row)
    for row in rows:
        data += pack(reduce(add, (scale(w, transport(x)) for w, x in zip(weights, row)), ZERO))
    return data + b''.join(map(pack, weights))


def transpose():
    # EVM big-endian load of four little-endian words. Move row bits
    # from the top of the bit index to the bottom, then reverse bytes.
    ops = ['let t']
    for k in (4, 2, 0):
        for i in (k, k+1):
            delta = 3 << i
            mask = sum(1 << j for j in range(256) if j >> i & 1 and not j >> (i+2) & 1)
            ops += [f't := and(xor(x,shr({delta},x)),{mask})',
                    f'x := xor(x,xor(t,shl({delta},t)))']
    for d in (32, 64, 128):
        mask = sum(1 << j for j in range(256) if not j & d)
        ops += [f'x := or(shl({d},and(x,{mask})),and(shr({d},x),{mask}))']
    return '\n'.join(ops)


def setup():
    for i in range(4):
        yield f'mcopy(add(tab,{64 << (3-i)}),add(w,{64*i}),64)'
    for n in range(1, 16):
        a = n & -n
        if n != a:
            for j in (0, 32):
                yield (f'mstore(add(tab,{64*n+j}),xor(mload(add(tab,{64*a+j})),'
                       f'mload(add(tab,{64*(n-a)+j}))))')


def wide_setup():
    # Build each 256-entry table by doubling a prefix with one more weight.
    for i in range(8):
        offset = 64 << i
        yield f"""{{
            let a := mload(add(w,{64*(7-i)}))
            let b := mload(add(w,{64*(7-i)+32}))
            for {{let p := tab}} lt(p,add(tab,{offset})) {{p := add(p,64)}} {{
                mstore(add(p,{offset}),xor(a,mload(p)))
                mstore(add(p,{offset+32}),xor(b,mload(add(p,32))))
            }}
        }}"""


def bench(wide=False):
    scratch, stride, width = (65536, 16384, 512) if wide else (8192, 1024, 256)
    init = wide_setup() if wide else setup()
    reads = []
    for i in range(0, 8, 2 if wide else 1):
        index = f'and(shr(s,mload(add(tmp,{32*i}))),15)'
        if wide:
            index = f'or(shl(4,{index}),and(shr(s,mload(add(tmp,{32*i+32}))),15))'
        reads.append(f"""{{
            let p := add(add(base,{stride*i//(2 if wide else 1)}),shl(6,{index}))
            lo := xor(lo,mload(p))
            hi := xor(hi,mload(add(p,32)))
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
        assembly ("memory-safe") {{
            function transpose(x) -> z {{ {transpose()} z := x }}
            function step(x) -> z {{
                z := xor(shl(1,and(x,{int('7fffffffffffffff'*4,16)})),
                         mul(and(shr(63,x),{int('0000000000000001'*4,16)}),27))
            }}
            let base := mload(0x40)
            let tmp := add(base,{scratch})
            let src := add(data,32)
            let end := add(src,14336)
            let expected := end
            calldatacopy(base,calldatasize(),{scratch})
            for {{let tab := base let w := add(end,3584)}} lt(tab,tmp)
                {{tab := add(tab,{stride}) w := add(w,{width})}} {{
                {' '.join(init)}
            }}
            ok := 1
            for {{}} lt(src,end) {{src := add(src,256)}} {{
                for {{let j := 0}} lt(j,256) {{j := add(j,32)}} {{
                    mstore(add(tmp,j),transpose(mload(add(src,j))))
                }}
                let lo := 0
                let hi := 0
                for {{let s := 256}} s {{}} {{
                    s := sub(s,4)
                    lo := step(lo)
                    hi := step(hi)
                    {' '.join(reads)}
                }}
                ok := and(ok,and(eq(lo,mload(expected)),eq(hi,mload(add(expected,32)))))
                expected := add(expected,64)
            }}
        }}
        emit log_named_uint("{8 if wide else 4}-bit table + transpose + 56 wire contractions + comparisons",start-gasleft());
    }}
}}
"""
    run_fixture(code, fixture())


if __name__ == '__main__':
    bench()
    bench(True)
