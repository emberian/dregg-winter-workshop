"""Time the original Quarter GF320 identity, including the batched weight equation."""
from functools import reduce
from pathlib import Path
from random import Random
from shutil import copy
from struct import iter_unpack, unpack_from
from subprocess import run
from tempfile import TemporaryDirectory

from native_basis import domain, mul, transport
from quotient_split import check, inv, quotient
from test_tower_wire import fixture, layout
from tower_fold import EVM, M, W, product


def inputs():
    raw = fixture(False)
    coeff = list(iter_unpack('<5Q', raw[:10280]))
    claims = list(iter_unpack('<5Q', raw[-2320:]))
    coords = unpack_from('<522Q', raw, 1330*8)
    roots = coords[::9]
    assert len(set(roots)) == 58
    norms = [inv(mul(row[1], row[1]) ^ row[1]) for row in domain(transport)[6:14]]
    for j, t in enumerate(roots):
        for i, k in enumerate(norms):
            t = mul(mul(t, t) ^ t, k)
            assert t == coords[9*j+i+1]
    weights = [inv(reduce(mul, (x ^ y for y in roots if x != y))) for x in roots]
    q = quotient(coeff, norms, roots)
    rng = Random(8341)
    z = tuple(rng.getrandbits(64) for _ in range(5))
    assert check(z, coeff, norms, roots, claims, weights, q)
    return dict(z=[z], coeff=coeff, claims=claims, hint=q, roots=roots, weights=weights, norms=norms)


def arithmetic(*, row=False):
    def five(fn, args):
        return ' '.join(f"{fn}({','.join(f'add({arg},{i})' for arg in args.split())})"
                        for i in range(0, 160, 32))

    multiply = row_arithmetic() if row else f"""
        {product()}
        function combine(dst,c,tmp) {{
            let u := mload(tmp)
            let v := and(mload(add(tmp,160)),{W})
            let a := xor(mload(c),and(xor(u,mulmod(v,{hex(1<<200)},{M})),{W}))
            let h := xor(mload(add(c,160)),and(xor(u,mload(add(tmp,320))),{W}))
            storePair(dst,a,h)
        }}
        // dst = a*b + c. All three products finish before any input is overwritten.
        function madd(dst,a,rhs,c,tmp) {{
            prod(a,rhs,tmp)
            prod(add(a,160),add(rhs,160),add(tmp,160))
            prod(add(a,320),add(rhs,320),add(tmp,320))
            {five('combine','dst c tmp')}
        }}
    """
    return f"""
        {multiply}
        function storePair(p,a,h) {{
            mstore(p,a)
            mstore(add(p,160),h)
            mstore(add(p,320),xor(a,h))
        }}
        function scalar(dst,a,k) {{
            let x := mload(a)
            let y := mload(add(a,160))
            let u := mload(k)
            let v := mload(add(k,32))
            let p := mulmod(x,u,{M})
            let q := and(mulmod(y,v,{M}),{W})
            storePair(dst,and(xor(p,mulmod(q,{hex(1<<200)},{M})),{W}),
                          and(xor(p,mulmod(xor(x,y),xor(u,v),{M})),{W}))
        }}
        function scale(dst,a,k) {{
            {' '.join(f'scalar(add(dst,{i}),add(a,{i}),k)' for i in range(0,160,32))}
        }}
    """


def row_arithmetic():
    """Inline five independent output lanes and share RHS forms across evaluations."""
    from tower_fold import row_products

    def combine(j):
        return f"""{{
            let x := add(tmp,{j})
            let u := mload(x)
            let v := and(mload(add(x,160)),{W})
            let lo := xor(mload(add(c,{j})),and(xor(u,mulmod(v,{hex(1<<200)},{M})),{W}))
            let h := xor(mload(add(c,{j+160})),and(xor(u,mload(add(x,320))),{W}))
            mstore(add(dst,{j}),lo)
            mstore(add(dst,{j+160}),h)
            mstore(add(dst,{j+320}),xor(lo,h))
        }}"""

    lanes = '\n'.join(combine(j) for j in range(0,160,32))
    return f"""
        {row_products()}
        function prepare(rhs,out) {{
            preparePlane(rhs,out)
            preparePlane(add(rhs,160),add(out,480))
            preparePlane(add(rhs,320),add(out,960))
        }}
        function madd(dst,a,rhs,c,tmp) {{
            prod(a,rhs,tmp)
            prod(add(a,160),add(rhs,160),add(tmp,160))
            prod(add(a,320),add(rhs,320),add(tmp,320))
            {lanes}
        }}
        function maddPrepared(dst,a,rhs,c,tmp) {{
            prodPrepared(a,rhs,tmp)
            prodPrepared(add(a,160),add(rhs,480),add(tmp,160))
            prodPrepared(add(a,320),add(rhs,960),add(tmp,320))
            {lanes}
        }}
    """


def benchmark():
    data = bytearray()
    pos, addresses = {}, []
    size = 0
    for name, items in inputs().items():
        pos[name] = len(data)
        addresses.append(f'let {name} := add(start,{size})')
        for item in items:
            for limb in (item if isinstance(item, tuple) else (item,)):
                data.extend(limb.to_bytes(8, 'big'))
            size += 480 if isinstance(item, tuple) else 64
    for name in ['zero', 't', 'work', 'van', 'cert', 'diff', 'aux', 'tmp']:
        addresses.append(f'let {name} := add(start,{size})')
        size += 480

    code = f"""
// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
interface Vm {{function readFileBinary(string calldata path) external view returns(bytes memory);}}
contract Full {{
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string k,uint v);
    function read() private view returns(bytes memory) {{return vm.readFileBinary("test/fixtures/q.bin");}}
    function test_good() public {{require(verify(read()));}}
    function test_badHigh() public {{alter({pos['claims']-8});}}
    function test_badClaim() public {{alter({pos['claims']+39});}}
    function test_badQ() public {{alter({pos['roots']-1});}}
    function test_badWeight() public {{alter({pos['weights']});}}
    function alter(uint i) private {{
        bytes memory b = read();
        b[i] ^= 0x01;
        require(!verify(b));
    }}
    function test_weightsAlone() public {{
        bytes memory b = read();
        for(uint i={pos['coeff']};i<{pos['roots']};i++) b[i]=0;
        require(verify(b));
        b[{pos['weights']}] ^= 0x01;
        require(!verify(b));
    }}
    function verify(bytes memory data) internal returns(bool ok) {{
      uint[4] memory g;
      assembly ("memory-safe") {{
        {layout()}
        {arithmetic()}
        let start := mload(0x40)
        {' '.join(addresses)}
        let then := gas()
        let src := add(data,32)
        for {{let d := start}} lt(d,roots) {{d := add(d,480)}} {{
            for {{let i := 0}} lt(i,160) {{i := add(i,32)}} {{
                let x := shr(192,mload(src))
                storePair(add(d,i),spread(x),spread(shr(32,x)))
                src := add(src,8)
            }}
        }}
        for {{let d := roots}} lt(d,zero) {{d := add(d,64)}} {{
            let x := shr(192,mload(src))
            mstore(d,spread(x))
            mstore(add(d,32),spread(shr(32,x)))
            src := add(src,8)
        }}
        mstore(g,sub(then,gas()))
        then := gas()
        calldatacopy(zero,calldatasize(),480)
        mcopy(t,z,480)
        let norm := norms
        for {{let n := 128}} n {{n := shr(1,n)}} {{
            let a := coeff
            for {{let d := coeff}} lt(d,add(coeff,mul(n,480))) {{d := add(d,480)}} {{
                madd(d,add(a,480),t,a,tmp)
                a := add(a,960)
            }}
            madd(t,t,t,t,tmp)
            scale(t,t,norm)
            norm := add(norm,64)
        }}
        madd(coeff,sub(claims,480),t,coeff,tmp)
        mstore(add(g,32),sub(then,gas()))
        then := gas()
        mcopy(work,sub(roots,480),480)
        for {{let a := sub(roots,480)}} gt(a,hint) {{}} {{
            a := sub(a,480)
            madd(work,work,z,a,tmp)
        }}
        mstore(add(g,64),sub(then,gas()))
        then := gas()
        mcopy(van,zero,480)
        storePair(van,1,0)
        mcopy(cert,zero,480)
        mcopy(diff,z,480)
        let y := claims
        let w := weights
        for {{let a := roots}} lt(a,weights) {{a := add(a,64)}} {{
            storePair(diff,xor(mload(z),mload(a)),xor(mload(add(z,160)),mload(add(a,32))))
            scale(aux,van,w)
            madd(cert,cert,diff,aux,tmp)
            madd(work,work,diff,zero,tmp)
            madd(work,aux,y,work,tmp)
            madd(van,van,diff,zero,tmp)
            y := add(y,480)
            w := add(w,64)
        }}
        mstore(cert,xor(mload(cert),1))
        ok := 1
        for {{let i := 0}} lt(i,320) {{i := add(i,32)}} {{
            ok := and(ok,iszero(mload(add(cert,i))))
            ok := and(ok,eq(mload(add(work,i)),mload(add(coeff,i))))
        }}
        mstore(add(g,96),sub(then,gas()))
      }}
      emit log_named_uint("spread",g[0]);
      emit log_named_uint("evaluate Y",g[1]);
      emit log_named_uint("evaluate Q",g[2]);
      emit log_named_uint("identity and weights",g[3]);
      emit log_named_uint("arithmetic",g[1]+g[2]+g[3]);
      emit log_named_uint("including spread",g[0]+g[1]+g[2]+g[3]);
    }}
}}
"""
    with TemporaryDirectory() as directory:
        root = Path(directory)
        (root / 'test/fixtures').mkdir(parents=True)
        (root / 'src').mkdir()
        copy(EVM / 'foundry.toml', root)
        (root / 'test/fixtures/q.bin').write_bytes(data)
        (root / 'test/Full.t.sol').write_text(code)
        run(['forge', 'test', '--offline', '--use', '0.8.30', '-vv'], cwd=root, check=True)


if __name__ == '__main__':
    benchmark()
