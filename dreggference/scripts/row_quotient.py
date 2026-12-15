"""Run the joined Lean row tree, Lean contraction and full GF320 quotient in Forge.

The quotient is a temporary gas instrument. Its wire inputs are the authenticated
row indices, folded leaf values and the 456 active projection coefficients.
The hint contains only the monomial quotient and barycentric weights (big-endian
tower limbs). No points, preprocessed projection, or challenge arrive as hints.
"""
from functools import reduce
from pathlib import Path
from shutil import copy
from struct import iter_unpack
from subprocess import run
from tempfile import TemporaryDirectory

from native_basis import ZERO, domain, mul, point, transport
from quotient_full import arithmetic
from quotient_split import check, inv, quotient
from test_tower_wire import layout
from tower_fold import EVM, convert

DOMAIN = domain(transport)[5:14]
NORMS = [inv(mul(row[1], row[1]) ^ row[1]) for row in DOMAIN]
COUNT = 456


def make_hint(tree, projection, claims):
    n = int.from_bytes(tree[48:80], 'big')
    assert 1 <= n <= 56 and len(tree) >= 80 + 288*n
    indices = [int.from_bytes(tree[p:p+32], 'big') for p in range(80, 80 + 288*n, 288)]
    assert indices == sorted(set(indices)) and indices[-1] < (1 << 18)
    roots = [point(DOMAIN[0], i) for i in indices]
    weights = [inv(reduce(mul, (x ^ y for y in roots if x != y), 1)) for x in roots]

    def read(raw):
        return [tuple(map(transport, c)) for c in iter_unpack('<5Q', raw)]

    coeff, values = read(projection), read(claims)
    assert len(coeff) == COUNT and len(values) == n
    # Reuse the power-of-two-plus-one reference division with zero high terms.
    padded = coeff + [ZERO] * (513 - COUNT)
    q = quotient(padded, NORMS, roots)
    assert not any(c != ZERO for c in q[COUNT-n:])
    assert check((13, 37, 0, 1, 9), padded, NORMS, roots, values, weights, q)
    return b''.join(x.to_bytes(8, 'big') for c in q[:COUNT-n] for x in c) + b''.join(
        w.to_bytes(8, 'big') for w in weights)


def code():
    basis = convert(8, wire=True)
    spread = layout().split('    function gather')[0]
    setup = '\n'.join(f'putK(add(norms,{i*64}),{k})' for i, k in enumerate(NORMS[:-1]))
    roots = '\n'.join(f'if and(idx,{1 << j}) {{ u := xor(u,{v}) }}'
                      for j, v in enumerate(DOMAIN[0][:-1]))
    return f"""
// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

abstract contract RowQuotient {{
    // Call after checking the tree, forming claims and binding Y to its transcript.
    function verifyQuotient(bytes memory tree, bytes memory coeff, bytes memory claims,
                            bytes memory hint) internal pure returns(bool ok) {{
        if(tree.length < 80 || coeff.length != 456*40) return false;
        uint n;
        assembly ("memory-safe") {{ n := mload(add(tree,80)) }}
        if(n == 0 || n > 56 || tree.length < 80 + 288*n || claims.length != 40*n ||
           hint.length != 40*(456-n)+8*n) return false;
        assembly ("memory-safe") {{
            {arithmetic()}
            {basis}
            {spread}
            function putK(p,x) {{
                mstore(p,spread(x))
                mstore(add(p,32),spread(shr(32,x)))
            }}
            function readTower(dst,p) {{
                for {{let j := 0}} lt(j,160) {{j := add(j,32)}} {{
                    let x := shr(192,mload(p))
                    storePair(add(dst,j),spread(x),spread(shr(32,x)))
                    p := add(p,8)
                }}
            }}
            function readWire(tab,p,dst) {{
                for {{let j := 0}} lt(j,160) {{j := add(j,32)}} {{
                    encode(tab,p,add(dst,j))
                    p := add(p,8)
                }}
            }}
            function digest(p) -> h {{ h := keccak256(add(p,32),mload(p)) }}
            function draw(z,buf,tr,co,cl,hi) {{
                // Two independent domain-separated 256-bit outputs, use 320 bits.
                mstore(add(buf,32),digest(tr))
                mstore(add(buf,64),digest(co))
                mstore(add(buf,96),digest(cl))
                mstore(add(buf,128),digest(hi))
                mstore(buf,"Dregg/RowQuotient/0")
                let lo := keccak256(buf,160)
                mstore(buf,"Dregg/RowQuotient/1")
                let top := keccak256(buf,160)
                mstore(buf,lo)
                mstore(add(buf,32),top)
                readTower(z,buf)
            }}
            function evaluateY(tab,y,z,norms,t,tmp) -> p {{
                // Reduce the 456 terms in place, carrying an unpaired term
                // forward without multiplying by a nonexistent high term.
                {setup}
                p := add(tmp,480)
                mcopy(t,z,480)
                for {{let d := p}} lt(d,add(p,218880)) {{d := add(d,480)}} {{
                    readWire(tab,y,d)
                    y := add(y,40)
                }}
                for {{let count := 456}} gt(count,1) {{count := shr(1,add(count,1))}} {{
                    let a := p
                    let limit := add(p,mul(shr(1,count),480))
                    for {{let d := p}} lt(d,limit) {{d := add(d,480)}} {{
                        madd(d,add(a,480),t,a,tmp)
                        a := add(a,960)
                    }}
                    if and(count,1) {{ mcopy(limit,a,480) }}
                    if gt(count,2) {{
                        madd(t,t,t,t,tmp)
                        scale(t,t,norms)
                        norms := add(norms,64)
                    }}
                }}
            }}
            function horner(r,z,q,w,t,tmp) {{
                w := sub(w,40)
                readTower(r,w)
                for {{}} gt(w,q) {{}} {{
                    w := sub(w,40)
                    readTower(t,w)
                    madd(r,r,z,t,tmp)
                }}
            }}
            function root(idx) -> u {{
                u := {DOMAIN[0][-1]}
                {roots}
            }}
            function checkRows(tab,z,r,idxPtr,y,w,count,tmp) -> valid {{
                let zero := add(r,480)
                let v := add(zero,480)
                let a := add(v,480)
                let diff := add(a,480)
                let vw := add(diff,480)
                let claim := add(vw,480)
                let k := add(claim,480)
                calldatacopy(zero,calldatasize(),1440)
                storePair(v,1,0)
                mcopy(diff,z,480)
                let last := 0
                for {{let i := 0}} lt(i,count) {{i := add(i,1)}} {{
                    let idx := mload(idxPtr)
                    if or(iszero(lt(idx,262144)),and(gt(i,0),iszero(gt(idx,last)))) {{ leave }}
                    last := idx
                    let u := root(idx)
                    storePair(diff,xor(mload(z),spread(u)),xor(mload(add(z,160)),spread(shr(32,u))))
                    putK(k,shr(192,mload(w)))
                    readWire(tab,y,claim)
                    scale(vw,v,k)
                    madd(a,a,diff,vw,tmp)
                    madd(r,r,diff,zero,tmp)
                    madd(r,vw,claim,r,tmp)
                    madd(v,v,diff,zero,tmp)
                    idxPtr := add(idxPtr,288)
                    y := add(y,40)
                    w := add(w,8)
                }}
                mstore(a,xor(mload(a),1))
                valid := 1
                for {{let i := 0}} lt(i,320) {{i := add(i,32)}} {{
                    valid := and(valid,iszero(mload(add(a,i))))
                }}
            }}
            let tab := mload(0x40)
            let z := add(tab,65536)
            let r := add(z,480)
            let tmp := add(r,4096)
            let w := add(add(hint,32),mul(40,sub(456,n)))
            draw(z,r,tree,coeff,claims,hint)
            loadBasis(tab)
            let result := evaluateY(tab,add(coeff,32),z,r,add(r,512),tmp)
            horner(r,z,add(hint,32),w,add(r,512),tmp)
            ok := checkRows(tab,z,r,add(tree,112),add(claims,32),w,n,tmp)
            for {{let i := 0}} lt(i,320) {{i := add(i,32)}} {{
                ok := and(ok,eq(mload(add(r,i)),mload(add(result,i))))
            }}
        }}
    }}
}}
"""


def benchmark():
    fixtures = EVM / 'test/fixtures'

    def load(name):
        return (fixtures / f'row-{name}.bin').read_bytes()

    hint = make_hint(load('tree'), load('y'), load('claims'))
    print(f'row quotient and weights: {len(hint)} bytes', flush=True)
    with TemporaryDirectory() as directory:
        root = Path(directory)
        (root / 'test/fixtures').mkdir(parents=True)
        (root / 'src').mkdir()
        (root / 'artifacts').mkdir()
        copy(EVM / 'foundry.toml', root)
        scripts = Path(__file__).resolve().parent
        joined = scripts / 'RowJoined.t.sol.in'
        copy(scripts / 'RowTranscript.sol.in', root / 'test/RowTranscript.sol')
        for name in ['RowFold', 'RowTree', 'Zku1SemVmVerifier']:
            copy(EVM / f'artifacts/{name}.bin', root / 'artifacts')
        for name in ['tree', 'y', 'weights', 'claims', 'fs']:
            copy(fixtures / f'row-{name}.bin', root / 'test/fixtures')
        (root / 'test/fixtures/row-hint.bin').write_bytes(hint)
        (root / 'test/RowQuotient.sol').write_text(code())
        copy(joined, root / 'test/RowJoined.t.sol')
        run(['forge', 'test', '--offline', '--use', '0.8.30', '-vv'], cwd=root, check=True)


if __name__ == '__main__':
    benchmark()
