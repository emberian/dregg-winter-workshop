"""Time a GF128 quotient identity on Quarter data transported to the proposed GF32 domain."""
from functools import reduce
from operator import xor
from pathlib import Path
from shutil import copy
from struct import unpack
from subprocess import run
from tempfile import TemporaryDirectory

from native_basis import domain, mul
from test_tower_wire import fixture, layout
from tower_fold import EVM, M, MASK, W, gf

# GF32[t]/(t²+t+x^25) extended by v²+v+x^25*t.
C = 1 << 25
MASK64 = (1 << 64) - 1
N = 58
BETA = 0x2d7fd2407740e1a0b675953ef6ad9501
Z = 0x588bc7c34833479838bbc56f24023722


def times(a, b):
    x, y = a & MASK64, a >> 64
    p, q = b & MASK64, b >> 64
    u = mul(x, p)
    return (u ^ mul(mul(y, q), C << 32)) | ((u ^ mul(x ^ y, p ^ q)) << 64)


def scale(a, k):
    return sum(gf((a >> i) & MASK, k) << i for i in range(0, 128, 32))


def inverse(x):
    assert x
    r = x
    for _ in range(30):
        r = gf(gf(r, r), x)
    return gf(r, r)


def powers(a):
    out = [1]
    for _ in range(9):
        out.append(times(out[-1], a))
    return out


def project(xs):
    return reduce(xor, (scale(p, x) for p, x in zip(powers(BETA), xs)))


def limbs(x):
    return [(x >> i) & MASK for i in range(0, 128, 32)]


def inputs():
    raw = fixture(True)
    coeffs = unpack('<2570I', raw[:10280])
    ys = unpack('<580I', raw[-2320:])
    coords = unpack('<522Q', raw[1330*8:1852*8])
    us = coords[::9]
    assert len(set(us)) == N
    weights = [inverse(reduce(gf, (x ^ y for y in us if y != x))) for x in us]
    rows = domain(lambda x: x)
    norms = [inverse(gf(r[1], r[1]) ^ r[1]) for r in rows[6:14]]
    for j in range(N):
        t = us[j]
        for i, k in enumerate(norms):
            t = gf(gf(t, t) ^ t, k)
            assert t == coords[9*j+i+1]

    # Convert the projected novel basis to monomials off-chain. Divide
    # successively by X + u_i, dropping the remainder of degree below 58.
    values = [project(coeffs[i:i+10]) for i in range(0, 2570, 10)]
    poly = [0] * 257
    basis = [[1]]
    linear = {1: 1}
    for s in range(9):
        for factor in list(basis):
            result = [0] * (len(factor) + (1 << s))
            for m, a in enumerate(factor):
                if a:
                    for n, b in linear.items():
                        result[m+n] ^= gf(a, b)
            basis.append(result)
            if len(basis) == 257:
                break
        if s < 8:
            square = {2*i: gf(x, x) for i, x in linear.items()}
            linear = {i: gf(norms[s], linear.get(i, 0) ^ square.get(i, 0))
                      for i in linear.keys() | square.keys()}
    for c, row in zip(values, basis):
        for m, a in enumerate(row):
            if a:
                poly[m] ^= scale(c, a)
    for x in us:
        for i in range(len(poly)-1, 0, -1):
            poly[i-1] ^= scale(poly[i], x)
        poly = poly[1:]
    assert len(poly) == 199
    return [*limbs(BETA), *limbs(Z), *coeffs, *ys, *us, *weights, *norms,
            *(a for x in poly for a in limbs(x))]


def spaced(x):
    return sum(((x >> i) & 1) << (8*i) for i in range(32))


def offsets():
    sizes = dict(beta=4, z=4, coeff=2570, claims=580, roots=58, weights=58, norms=8,
                 quotient=796, pw=40, t=4, work=4, total=4, van=4, diff=4, aux=4, cert=4)
    pos = 0
    out = {}
    for name, n in sizes.items():
        out[name] = pos
        pos += n*32
    return out


# Offsets are in 32-byte expanded EVM words, each read from four bytes.
INPUT_BYTES = offsets()['pw'] // 8


def code(batch):
    addr = '\n'.join(f'let {k} := add(start,{v})' for k, v in offsets().items())
    lanes = range(0, 128, 32)
    plus = '\n'.join(f'mstore(add(dst,{i}),xor(mload(add(a,{i})),mload(add(b,{i}))))' for i in lanes)
    stretch = '\n'.join(f'mstore(add(dst,{i}),f(mload(add(a,{i})),k))' for i in lanes)
    copy4 = '\n'.join(f'mstore(add(dst,{i}),mload(add(a,{i})))' for i in lanes)
    # First coordinate has coefficient 1. Accumulate all other powers in registers.
    projection = ['let r0 := mload(a)', 'let r32 := 0', 'let r64 := 0', 'let r96 := 0']
    for j in range(1, 10):
        projection.append(f'let k{j} := mload(add(a,{32*j}))')
        for i in lanes:
            projection.append(f'r{i} := xor(r{i},mulmod(k{j},mload(add(p,{128*j+i})),{M}))')
    projection.extend(f'mstore(add(a,{i}),and(r{i},{W}))' for i in lanes)
    return f"""
// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
interface Vm {{function readFileBinary(string calldata path) external view returns(bytes memory);}}
contract Quotient {{
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string k,uint v);
    function test_good() public {{ require(check(vm.readFileBinary("test/fixtures/q.bin"))); }}
    function test_length() public {{
        bytes memory data = vm.readFileBinary("test/fixtures/q.bin");
        require(data.length == {INPUT_BYTES});
        require(!check(new bytes(0)));
        require(!check(bytes.concat(data, hex"00")));
        require(!check(bytes.concat(data, hex"00000000")));
        assembly ("memory-safe") {{ mstore(data, sub(mload(data),1)) }}
        require(!check(data));
        assembly ("memory-safe") {{ mstore(data, sub(mload(data),3)) }}
        require(!check(data));
    }}
    function test_badQuotient() public {{ altered({offsets()['quotient']//8 + 3}); }}
    function test_badClaim() public {{ altered({offsets()['claims']//8 + 39}); }}
    function test_badWeight() public {{ altered({offsets()['weights']//8 + 3}); }}
    function test_badHigh() public {{ altered({offsets()['claims']//8 - 1}); }}
    function test_weightsAlone() public {{
        // If Y, Q and all y_i vanish, the main identity permits any weights.
        bytes memory data = vm.readFileBinary("test/fixtures/q.bin");
        for (uint i = {offsets()['coeff']//8}; i < {offsets()['roots']//8}; ++i) data[i] = 0;
        for (uint i = {offsets()['quotient']//8}; i < data.length; ++i) data[i] = 0;
        require(check(data));
        data[{offsets()['weights']//8 + 3}] ^= bytes1(uint8(1));
        require(!check(data));
    }}
    function altered(uint pos) private {{
        bytes memory data = vm.readFileBinary("test/fixtures/q.bin");
        data[pos] ^= bytes1(uint8(1));
        require(!check(data));
    }}
    function check(bytes memory data) internal returns(bool ok) {{
      if (data.length != {INPUT_BYTES}) return false;
      uint[6] memory g;
      assembly ("memory-safe") {{
        {layout()}
        function f(a,b) -> c {{ c := and(mulmod(a,b,{M}),{W}) }}
        function pair(a,b,c,d) -> x,y {{
            let u := f(a,c)
            x := xor(u,f(f(b,d),{hex(spaced(C))}))
            y := xor(u,f(xor(a,b),xor(c,d)))
        }}
        function times(dst,a,b) {{
            let u,v := pair(mload(a),mload(add(a,32)),mload(b),mload(add(b,32)))
            let h,k := pair(mload(add(a,64)),mload(add(a,96)),mload(add(b,64)),mload(add(b,96)))
            let e,j := pair(xor(mload(a),mload(add(a,64))),xor(mload(add(a,32)),mload(add(a,96))),
                            xor(mload(b),mload(add(b,64))),xor(mload(add(b,32)),mload(add(b,96))))
            mstore(dst,xor(u,f(k,{hex(spaced(gf(C,C)))})))
            mstore(add(dst,32),xor(v,f(xor(h,k),{hex(spaced(C))})))
            mstore(add(dst,64),xor(e,u))
            mstore(add(dst,96),xor(j,v))
        }}
        function plus(dst,a,b) {{ {plus} }}
        function stretch(dst,a,k) {{ {stretch} }}
        function cp(dst,a) {{ {copy4} }}
        function project(a,p) {{ {' '.join(projection)} }}
        let start := mload(0x40)
        {addr}
        let then := gas()
        let src := add(data,32)
        for {{let dest := start}} lt(dest,pw) {{dest := add(dest,32)}} {{
            mstore(dest,spread(shr(224,mload(src))))
            src := add(src,4)
        }}
        mstore(g,sub(then,gas()))
        then := gas()
        cp(add(pw,128),beta)
        for {{let a := add(pw,256)}} lt(a,t) {{a := add(a,128)}} {{
            times(a,sub(a,128),beta)
        }}
        for {{let a := coeff}} lt(a,roots) {{a := add(a,320)}} {{
            project(a,pw)
        }}
        mstore(add(g,32),sub(then,gas()))
        then := gas()
        cp(t,z)
        let norm := norms
        for {{let n := 128}} n {{n := shr(1,n)}} {{
            let a := coeff
            for {{let d := coeff}} lt(d,add(coeff,mul(n,320))) {{d := add(d,320)}} {{
                times(work,add(a,320),t)
                plus(d,a,work)
                a := add(a,640)
            }}
            times(work,t,t)
            plus(work,t,work)
            stretch(t,work,mload(norm))
            norm := add(norm,32)
        }}
        times(work,t,sub(claims,320)) // high coefficient is immediately before claims
        plus(coeff,coeff,work)
        mstore(add(g,64),sub(then,gas()))
        then := gas()
        cp(work,sub(pw,128))
        for {{let a := sub(pw,256)}} gt(add(a,128),quotient) {{a := sub(a,128)}} {{
            times(work,work,z)
            plus(work,work,a)
        }}
        mstore(add(g,96),sub(then,gas()))
        then := gas()
        let w := weights
        ok := 1
        if {int(not batch)} {{
            for {{let a := roots}} lt(a,weights) {{a := add(a,32)}} {{
                let u := mload(a)
                let x := mload(w)
                for {{let b := roots}} lt(b,weights) {{b := add(b,32)}} {{
                    x := f(x,or(xor(u,mload(b)),eq(a,b)))
                }}
                ok := and(ok,eq(x,1))
                w := add(w,32)
            }}
        }}
        mstore(add(g,128),sub(then,gas()))
        then := gas()
        // Accumulate Q times the running vanishing polynomial and the
        // barycentric numerator together, without dividing by z + u_i.
        plus(van,z,z)
        mstore(van,1)
        if {int(batch)} {{ plus(cert,z,z) }}
        w := weights
        let y := claims
        cp(diff,z)
        for {{let a := roots}} lt(a,weights) {{a := add(a,32)}} {{
            mstore(diff,xor(mload(z),mload(a)))
            times(work,work,diff)
            stretch(aux,y,mload(w))
            times(aux,aux,van)
            plus(work,work,aux)
            if {int(batch)} {{
                times(cert,cert,diff)
                stretch(aux,van,mload(w))
                plus(cert,cert,aux)
            }}
            times(van,van,diff)
            y := add(y,320)
            w := add(w,32)
        }}
        if {int(batch)} {{ mstore(cert,xor(mload(cert),1)) }}
        plus(total,work,coeff)
        for {{let i := 0}} lt(i,128) {{i := add(i,32)}} {{
            if {int(batch)} {{ ok := and(ok,iszero(mload(add(cert,i)))) }}
            ok := and(ok,iszero(mload(add(total,i))))
        }}
        mstore(add(g,160),sub(then,gas()))
      }}
      emit log_named_uint("spread",g[0]);
      emit log_named_uint("projection",g[1]);
      emit log_named_uint("evaluate Y",g[2]);
      emit log_named_uint("evaluate Q",g[3]);
      emit log_named_uint("weights",g[4]);
      emit log_named_uint("identity",g[5]);
    }}
}}
"""


if __name__ == '__main__':
    with TemporaryDirectory() as directory:
        root = Path(directory)
        (root / 'test/fixtures').mkdir(parents=True)
        (root / 'src').mkdir()
        copy(EVM / 'foundry.toml', root)
        data = b''.join(x.to_bytes(4,'big') for x in inputs())
        if len(data) != INPUT_BYTES:
            raise ValueError('quotient fixture has the wrong length')
        (root / 'test/fixtures/q.bin').write_bytes(data)
        for batch in (False, True):
            print('Batched weights' if batch else 'Exact weights', flush=True)
            (root / 'test/Quotient.t.sol').write_text(code(batch))
            run(['forge', 'test', '--offline', '--use', '0.8.30', '-vv'], cwd=root, check=True)
