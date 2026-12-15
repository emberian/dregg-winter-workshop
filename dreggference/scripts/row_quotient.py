"""Run the joined Lean row tree, Lean contraction and full GF320 quotient in Forge.

The quotient is a temporary gas instrument. Its wire inputs are the authenticated
row indices, folded leaf values and the 456 active projection coefficients.
The hint contains only the monomial quotient and barycentric weights.
Each quotient coefficient interleaves the first four tower limbs into a single
word. The final limb and weights use big-endian tower order. No points,
preprocessed projection, or challenge arrive as hints.
"""
import argparse
import os
import re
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
from tower_fold import EVM, W, convert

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
    return b''.join(pack_tower(c) for c in q[:COUNT-n]) + b''.join(
        w.to_bytes(8, 'big') for w in weights)


def pack_tower(c):
    # Each byte holds one bit of eight GF32 limbs. One mask and shift
    # recovers each of those limbs in the byte-spaced MULMOD basis.
    v = sum(((word >> bit) & 1) << (8*(bit % 32) + 2*j + bit//32)
            for j, word in enumerate(c[:4]) for bit in range(64))
    return v.to_bytes(32, 'big') + c[4].to_bytes(8, 'big')


def first_three_rounds():
    # Process each aligned group of eight as a stack of completed subtrees.
    # Before coefficient i there is one stack entry per set bit of i.
    def slot(ptr, j):
        return f'add({ptr},{480*j})'

    steps = []
    for i in range(8):
        j = i.bit_count()
        steps.append(f'readWire(tab,add(y,{40*i}),{slot("d",j)})')
        for k in range(3):
            if not ((i >> k) & 1):
                break
            lo, hi = slot("d", j-1), slot("d", j)
            steps.append(f'maddPrepared({lo},{hi},add(mat,{1440*k}),{lo},tmp)')
            j -= 1
    return '\n'.join(steps)


def code():
    basis = convert(8, wire=True)
    read = '\n'.join(f'encode(tab,add(p,{8*i}),add(dst,{32*i}))' for i in range(5))
    unpack = '\n'.join(f'storePair(add(dst,{i*32}),and(shr({2*i},v),{W}),'
                       f'and(shr({2*i+1},v),{W}))' for i in range(4))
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
            {arithmetic(row=True)}
            {basis}
            {spread}
            function putK(p,x) {{
                mstore(p,spread(x))
                mstore(add(p,32),spread(shr(32,x)))
            }}
            function readTower(dst,p) {{
                let v := mload(p)
                {unpack}
                let x := shr(192,mload(add(p,32)))
                storePair(add(dst,128),spread(x),spread(shr(32,x)))
            }}
            function readWire(tab,p,dst) {{
                {read}
            }}
            function digest(p) -> h {{ h := keccak256(add(p,32),mload(p)) }}
            function draw(z,buf,tr,co,cl,hi) {{
                // Two independent domain-separated 256-bit outputs, use 320 bits.
                mstore(add(buf,32),digest(tr))
                mstore(add(buf,64),digest(co))
                mstore(add(buf,96),digest(cl))
                mstore(add(buf,128),digest(hi))
                mstore(buf,"Dregg/RowPacked/0")
                let lo := keccak256(buf,160)
                mstore(buf,"Dregg/RowPacked/1")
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
                // The first three tower coordinates are shared by all 57
                // octets. Store just 57 results plus three scratch slots.
                for {{let i := 0}} lt(i,1440) {{i := add(i,480)}} {{
                    let prev := add(t,i)
                    let next := add(prev,480)
                    madd(next,prev,prev,prev,tmp)
                    scale(next,next,norms)
                    norms := add(norms,64)
                }}
                // Scratch holds tmp plus up to 60 expanded coefficients.
                // Each prepared multiplier uses 3 planes of 15 words.
                let mat := add(tmp,29280)
                prepare(t,mat)
                prepare(add(t,480),add(mat,1440))
                prepare(add(t,960),add(mat,2880))
                for {{let d := p}} lt(d,add(p,mul(57,480))) {{d := add(d,480)}} {{
                    {first_three_rounds()}
                    y := add(y,320)
                }}
                t := add(t,1440)
                for {{let count := 57}} gt(count,1) {{count := shr(1,add(count,1))}} {{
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
                // The octet challenge tables are dead after evaluateY.
                let mat := add(tmp,29280)
                prepare(z,mat)
                w := sub(w,40)
                readTower(r,w)
                for {{}} gt(w,q) {{}} {{
                    w := sub(w,40)
                    readTower(t,w)
                    maddPrepared(r,r,mat,t,tmp)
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


SCHEDULES = {'Everyday80': 42, 'Standard128': 56}


def benchmark(profile, fixtures, osaka=None):
    draws = SCHEDULES[profile]

    def load(name):
        return (fixtures / f'row-{name}.bin').read_bytes()

    proof = load('proof')
    expected_tag = {'Everyday80': b'JSPER42', 'Standard128': b'JSPQR56'}[profile]
    if not proof.startswith(expected_tag):
        raise ValueError(f'Expected {expected_tag!r} in {fixtures}, select matching --profile and --fixtures')
    hint = make_hint(load('tree'), load('y'), load('claims'))
    print(f'{profile} row measurement: {draws} draws, 18 grind bits, '
          f'{len(proof)} proof bytes, {len(hint)} hint bytes', flush=True)
    with TemporaryDirectory() as directory:
        root = Path(directory)
        (root / 'test/fixtures').mkdir(parents=True)
        (root / 'src').mkdir()
        (root / 'artifacts').mkdir()
        copy(EVM / 'foundry.toml', root)
        scripts = Path(__file__).resolve().parent
        joined = scripts / 'RowJoined.t.sol.in'
        transcript = (scripts / 'RowTranscript.sol.in').read_text()
        (root / 'test/RowTranscript.sol').write_text(transcript.replace('@ROW_DRAWS@', str(draws)))
        for name in ['RowFold', 'RowTree', 'RowScalar', 'RowBind', 'RowFunctional', 'RowSlots', 'RowWord', 'RowPage']:
            copy(EVM / f'artifacts/{name}.bin', root / 'artifacts')
        prefix = 'RowPrefixEveryday' if draws == 42 else 'RowPrefix'
        copy(EVM / f'artifacts/{prefix}.bin', root / 'artifacts/RowPrefix.bin')
        for name in ['tree', 'y', 'weights', 'claims', 'fs', 'scalar', 'proof', 'statement']:
            copy(fixtures / f'row-{name}.bin', root / 'test/fixtures')
        pending = load('bind')
        assert len(pending) == 142312
        slots = b''.join(pending[i+8:i+48] for i in range(1032, len(pending)-2560, 240))
        compact = pending[:1032] + slots + pending[-2560:]
        (root / 'test/fixtures/row-bind.bin').write_bytes(compact)
        from row_word import PLAN, evaluate
        plan = PLAN.read_bytes()
        (root / 'test/fixtures/row-word-plan.bin').write_bytes(plan)
        (root / 'test/fixtures/row-word-expected.bin').write_bytes(evaluate(load('trace'), pending, plan))
        from row_slots import hints
        (root / 'test/fixtures/row-terminals.bin').write_bytes(hints(compact))
        copy(scripts / 'RowContractions.sol.in', root / 'test/RowContractions.sol')
        if osaka:
            from row_program import compile_stages
            blocks = compile_stages(scripts,root)
        (root / 'test/fixtures/row-hint.bin').write_bytes(hint)
        (root / 'test/RowQuotient.sol').write_text(code())
        copy(joined, root / 'test/RowJoined.t.sol')
        result = run(['forge', 'test', '-j2', '--offline', '--use', '0.8.30', '-vv'],
                     cwd=root, text=True, stdout=-1)
        print(result.stdout, end='')
        result.check_returncode()
        totals = re.findall(r'joined incl bind, claims and h supplied:\s*(\d+)', result.stdout)
        if len(totals) != 1:
            raise ValueError("Expected a single scalar-inclusive measurement")
        if osaka:
            from row_osaka import measure
            measure(root, EVM, osaka.read_bytes(), profile, load, compact, hint, blocks)
        return int(totals[0])


def parse_args(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument('--profile', choices=SCHEDULES, default=os.getenv('DREGG_ROW_TIER', 'Everyday80'))
    parser.add_argument('--fixtures', type=Path, default=os.getenv('ROW_FIXTURES', EVM / 'test/fixtures'))
    parser.add_argument('--osaka', type=Path, help="browser envelope for staged proof verification")
    return parser.parse_args()


if __name__ == '__main__':
    args = parse_args(__doc__)
    benchmark(args.profile, args.fixtures, args.osaka)
