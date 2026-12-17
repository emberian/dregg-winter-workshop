"""Fold and select the STIR rows of both Plonky3 keccak64 profiles.

A pure arithmetic component. Inputs must already be transcript-derived
and authenticated against the appropriate commitment by the caller.

Input is P3Transcript's 32 LE192 challenges, one BE32 index per query,
then three trees of leaves in draw order. Return the folded values followed
by the query selector coordinates in 32-byte packed WIDE representation.
The 5 and 8 log inverse rates require 96 and 66 query rows, respectively. The P3Constraints kernel consumes this order.
Each query's coordinates run from W_(k-1) through W_0. No authentication
or sumcheck comparisons are performed in the folding kernel itself.
"""

import struct
from functools import reduce
from operator import xor
from pathlib import Path

from native_basis import transport
from p3_profile import NORMAL, PROFILES
from row_wide import WIDE_OPS
from tower_fold import M, W

BASE = (1 << 64) - 1
DEPTHS = (18, 16, 15)
VARIABLES = (13, 9, 5)
QUERIES = (43, 31, 22)
WIDTHS = (8, 24, 24)
SELECTORS = sum(n * k for n, k in zip(QUERIES, VARIABLES, strict=True))
IN_BYTES = 1152 + sum(n * w * 16 for n, w in zip(QUERIES, WIDTHS, strict=True))
OUT_BYTES = 32 * (sum(QUERIES) + SELECTORS)


def pack64(x):
    """Native Poly64 bits to a pair of bitplanes in the EVM tower basis."""
    assert 0 <= x <= BASE
    a = transport(x)
    return sum(((a >> j & 1) + 2 * (a >> (32 + j) & 1)) << (8 * j) for j in range(32))


def pack(x):
    """Native Poly192 integer with coefficient zero at the low end."""
    return sum(pack64((x >> (64 * i)) & BASE) << (2 * i) for i in range(3))


def mul64(x, y):
    r = 0
    while y:
        if y & 1:
            r ^= x
        x = ((x << 1) & BASE) ^ (27 if x >> 63 else 0)
        y >>= 1
    return r


def mul(x, y):
    p = [0] * 5
    for i in range(3):
        for j in range(3):
            p[i + j] ^= mul64(x >> (64 * i) & BASE, y >> (64 * j) & BASE)
    for i in (4, 3):
        p[i - 2] ^= p[i]
        p[i - 3] ^= p[i]
    return sum(v << (64 * i) for i, v in enumerate(p[:3]))


def cantor_basis():
    # Plonky3 0d80373, binary-field/src/{cantor,clmul/basis,poly64}.rs.
    # The bit pattern of each tower coefficient uses the monomial basis
    # of products of generator subsets. Only vectors 0..21 are needed.
    images = (
        0x19C9369F278ADC03,
        0xFC39A481A127AA9D,
        0xAE4AB74040E79118,
        0xED58CAFEF8F22BC9,
        0xEA6B20D915FDBB77,
        0x3F2A7C501E898BCD,
    )
    bits = (
        1,
        2,
        0xC,
        6,
        0x66,
        0xBE,
        0x36,
        0xAC,
        0x1444,
        0x28F6,
        0xC70E,
        0x61B0,
        0x67E6,
        0xE4E8,
        0x62F4,
        0xCD68,
        0x110A454,
        0x220108C,
        0x0CC04AE6,
        0x06608FE0,
        0x66764360,
        0xBECBA7E2,
    )
    powers = [1]
    for x in images:
        powers += [mul64(y, x) for y in powers]
    basis = [reduce(xor, (y for i, y in enumerate(powers) if v >> i & 1)) for v in bits]
    assert all(
        (mul64(b, b) ^ b) == a for a, b in zip([0] + basis[:-1], basis, strict=True)
    )
    return basis


CANTOR = cantor_basis()


def domain_point(idx):
    return reduce(xor, (v for i, v in enumerate(CANTOR) if idx >> i & 1), 0)


def payload(path, transcript, profile=NORMAL):
    assert len(transcript) == profile.draws
    groups = []
    for i, (n, w) in enumerate(zip(profile.counts, WIDTHS, strict=True)):
        raw = (Path(path) / f"tree{i}-rows.bin").read_bytes()
        assert len(raw) == n * w * 16
        groups.append(raw)
    return transcript + b"".join(groups)


def fold(vals, coins):
    for x in coins:
        vals = [a ^ mul(a ^ b, x) for a, b in zip(vals[::2], vals[1::2], strict=True)]
    assert len(vals) == 1
    return vals[0]


def readings(data, profile=NORMAL):
    assert len(data) == profile.draws + sum(profile.rows)

    def read(p, n):
        return int.from_bytes(data[p : p + n], "little")

    indices = struct.unpack_from(f">{sum(profile.counts)}I", data, 768)
    at = profile.draws
    it = iter(indices)
    for r, (n, w, d, k) in enumerate(
        zip(profile.counts, WIDTHS, profile.depths, VARIABLES, strict=True)
    ):
        # WHIR Suffix reverses the challenge vector before MSB-first
        # polynomial evaluation, hence adjacent entries use draw zero.
        coins = [read(24 * (11 + 6 * r + j), 24) for j in range(4)]
        for _ in range(n):
            i = next(it)
            assert i < (1 << d)
            values = [read(at + w * j, w) for j in range(16)]
            at += w * 16
            point = [domain_point(i)]
            for _ in range(1, k):
                x = point[-1]
                point.append(mul64(x, x) ^ x)
            assert point == [domain_point(i >> j) for j in range(k)]
            yield fold(values, coins), point[::-1]
    assert at == len(data)


def reference(data, profile=NORMAL):
    folds, points = zip(*readings(data, profile))
    return b"".join(pack(x).to_bytes(32, "big") for x in folds) + b"".join(
        pack64(x).to_bytes(32, "big") for p in points for x in p
    )


def check_final(path, data, profile=NORMAL):
    final = (path / "final-poly.bin").read_bytes()
    coeffs = [
        int.from_bytes(final[j : j + 24], "little") for j in range(0, len(final), 24)
    ]
    assert len(coeffs) == 32
    # SelectStatement::verify uses monomials on additive coordinates,
    # distinct from the multilinear interpolation on the queried rows.
    for expected, points in list(readings(data, profile))[-profile.counts[2] :]:
        vals = coeffs
        for x in reversed(points):
            vals = [a ^ mul(b, x) for a, b in zip(vals[::2], vals[1::2], strict=True)]
        assert vals == [expected]


def _table_steps():
    # For a doubling of length 2^j, slots 128+j hold the generators
    # through j=7. We load the last one before overwriting its half.
    # Unroll the short prefixes exactly and tile longer ones by 32.
    code = []
    for j in range(8):
        width = 1 << j
        tile = min(width, 32)
        code.append(f"{{ let x:=mload(add(base,{4096 + j * 32}))")
        if tile < width:
            code.append(
                f"for {{let p:=base}} lt(p,add(base,{32 * width})) {{p:=add(p,{32 * tile})}} {{"
            )
        else:
            code.append("let p:=base")
        for i in range(tile):
            code.append(
                f"mstore(add(p,{32 * (i + width)}),xor(mload(add(p,{32 * i})),x))"
            )
        if tile < width:
            code.append("}")
        code.append("}")
    return " ".join(code)


def _conversion(fixed_tab, single_word):
    """Self-contained Yul. tab is caller-owned 65536-byte scratch memory."""
    stores = []
    loads = []
    for block in range(8):
        for j in range(8):
            v = pack64(1 << (56 - 8 * block + j))
            stores.append(f"mstore(add(tab,{8192 * block + 32 * (128 + j)}),{hex(v)})")
        base = (
            f"add(tab,{8192 * block})"
            if fixed_tab is None
            else str(fixed_tab + 8192 * block)
        )
        loads.append(f"mload(add({base},and(shr({187 + 8 * block},x),8160)))")
    if single_word:
        # One CALLDATALOAD covers all 24 bytes. Select each byte directly
        # from its unshifted slot before combining the three packed limbs.
        def coefficient(i):
            return reduce(
                lambda a, b: f"xor({a},{b})",
                [
                    f"mload(add({fixed_tab + 8192 * j},and(shr({187 - 64 * i + 8 * j},x),8160)))"
                    for j in range(8)
                ],
            )

        read = f"let x:=calldataload(src) r:=or({coefficient(0)},or(shl(2,{coefficient(1)}),shl(4,{coefficient(2)})))"
    else:
        read = "r:=or(readFold64(tab,src),or(shl(2,readFold64(tab,add(src,8))),shl(4,readFold64(tab,add(src,16)))))"
    expand = [
        f"mstore(add(add(p,delta),{i}),xor(mload(add(p,{i})),v))"
        for i in range(0, 256, 32)
    ]
    steps = (
        _table_steps()
        if single_word
        else f"""
                    let addr:=add(base,4096)
                    for {{let delta:=32}} lt(delta,8192) {{delta:=shl(1,delta)}} {{
                        let v:=mload(addr)
                        addr:=add(addr,32)
                        for {{let p:=base}} lt(p,add(base,delta)) {{p:=add(p,256)}} {{
                            {" ".join(expand)}
                        }}
                    }}
    """
    )
    return f"""
            function initFoldBasis(tab) {{
                {" ".join(stores)}
                for {{let base:=tab}} lt(base,add(tab,65536)) {{base:=add(base,8192)}} {{
                    mstore(base,0)
                    {steps.strip()}
                }}
            }}
            function readFold64(tab,src) -> r {{
                let x:=calldataload(src)
                r:={reduce(lambda a, b: f"xor({a},{b})", loads)}
            }}
            function readFold192(tab,src) -> r {{
                {read}
            }}
    """


def conversion(fixed_tab=None):
    """Self-contained Yul. tab is caller-owned 65536-byte scratch memory."""
    return _conversion(fixed_tab, False)


def selector_basis(profile):
    # In Plonky3's Cantor basis W_j(domain_point(i)) = domain_point(i>>j).
    # Every used vector lies in the GF32 subfield in the packed EVM basis.
    init = []
    for j, x in enumerate(CANTOR[: max(profile.depths)]):
        v = pack64(x)
        assert not v & ~int(W, 16)
        init.append(
            f"addGenerator(add(tab,{2048 * (j // 6)}),{32 << (j % 6)},{hex(v)})"
        )
    higher = (
        "mload(add(add(tab,6144),and(shr(13,index),2016)))"
        if max(profile.depths) > 18
        else "0"
    )
    return f"""
            function addGenerator(p,delta,v) {{
                for {{let end:=add(p,delta)}} lt(p,end) {{p:=add(p,32)}} {{
                    mstore(add(p,delta),xor(mload(p),v))
                }}
            }}
            function selectors(tab,indices,out,n,bits,limit) -> pos {{
                for {{let end:=add(indices,mul(4,n))}} lt(indices,end) {{indices:=add(indices,4)}} {{
                    let index:=shr(224,calldataload(indices))
                    if iszero(lt(index,limit)) {{ revert(0,0) }}
                    let dst:=out
                    out:=add(out,mul(32,bits))
                    for {{let p:=out}} gt(p,dst) {{}} {{
                        p:=sub(p,32)
                        let v:=mload(add(tab,and(shl(5,index),2016)))
                        let w:=mload(add(add(tab,2048),and(shr(1,index),2016)))
                        let u:=mload(add(add(tab,4096),and(shr(7,index),2016)))
                        mstore(p,xor(v,xor(w,xor(u,{higher}))))
                        index:=shr(1,index)
                    }}
                }}
                pos:=out
            }}
            function initSelectors(tab) {{
                mstore(tab,0)
                mstore(add(tab,2048),0)
                mstore(add(tab,4096),0)
                mstore(add(tab,6144),0)
                {" ".join(init)}
            }}
    """


def _packed_selectors(profile):
    # In Plonky3's Cantor basis W_j(domain_point(i)) = domain_point(i>>j).
    # Each used vector is in the GF32 subfield and needs one bit per byte
    # after packing. Interleave eight consecutive W_j values in one word.
    width = max(profile.depths)
    assert width <= len(CANTOR)
    basis = [pack64(x) for x in CANTOR[:width]]
    assert all((x & ~int(W, 16)) == 0 for x in basis)
    init = []
    for j in range(width):
        v = sum(basis[j - b] << b for b in range(min(8, j + 1)))
        init.append(
            f"addGenerator(add(tab,{2048 * (j // 6)}),{32 << (j % 6)},{hex(v)})"
        )

    # The same six-bit lookup tables apply at shifts 0 and 8. Emit the
    # 13, 9 and 5 coordinate schedules in descending order for the caller.
    def group(bits, depth):
        def lookup(block, shift):
            offset = block * 6 + shift - 5
            part = f"shr({offset},x)" if offset >= 0 else f"shl({-offset},x)"
            return f"mload(add({profile.fold + 128 + block * 2048},and({part},2016)))"

        code = []
        for j in range(0, bits, 8):
            values = [lookup(i, j) for i in range((depth - j + 5) // 6)]
            code.append("{ let y:=" + reduce(lambda a, b: f"xor({a},{b})", values))
            for b in range(min(8, bits - j)):
                code.append(
                    f"mstore(add(p,{(bits - j - 1 - b) * 32}),and(shr({b},y),{W}))"
                )
            code.append("}")
        return " ".join(code)

    pos = 768
    at = 128 + sum(profile.counts) * 32
    loops = []
    for k, d, n in zip(VARIABLES, profile.depths, profile.counts, strict=True):
        loops.append(f"""
            {{
                let p:={at}
                for {{let i:={pos}}} lt(i,{pos + 4 * n}) {{i:=add(i,4)}} {{
                    let x:=shr(224,calldataload(i))
                    if iszero(lt(x,{1 << d})) {{ revert(0,0) }}
                    {group(k, d)}
                    p:=add(p,{32 * k})
                }}
            }}
        """)
        pos += 4 * n
        at += 32 * k * n
    assert pos == profile.draws and at == 128 + profile.fold
    return f"""
            function addGenerator(p,delta,v) {{
                for {{let end:=add(p,delta)}} lt(p,end) {{p:=add(p,32)}} {{
                    mstore(add(p,delta),xor(mload(p),v))
                }}
            }}
            function selectors(tab) {{
                mstore(tab,0)
                mstore(add(tab,2048),0)
                mstore(add(tab,4096),0)
                mstore(add(tab,6144),0)
                {" ".join(init)}
                {" ".join(loops)}
            }}
    """


def arithmetic():
    body = (
        """
            function limb(a,i) -> v {v:=and(shr(i,a),@W@)}
            function f(a,b) -> v {v:=and(mulmod(a,b,@M@),@W@)}
            function pack(a,b,c,d) -> v {v:=or(or(a,shl(1,b)),or(shl(2,c),shl(3,d)))}
            function pair(a,b,c,d) -> lo,hi {
                let u:=mulmod(a,c,@M@)
                lo:=and(xor(u,mulmod(f(b,d),@C@,@M@)),@W@)
                hi:=and(xor(u,mulmod(xor(a,b),xor(c,d),@M@)),@W@)
            }
    """
        + WIDE_OPS
    )
    return body.replace("@W@", W).replace("@M@", M).replace("@C@", hex(1 << 200))


def cached_arithmetic():
    # Each 192-bit product decomposes into three cubic products over GF32.
    # Cache six linear forms of each right operand on all three planes.
    # Expanding backwards means no weight is overwritten before use.

    return (
        """
            function cubicPrep(w,p) {
                let a:=limb(w,0)
                let b:=limb(w,2)
                let c:=limb(w,4)
                mstore(p,a)
                mstore(add(p,32),b)
                mstore(add(p,64),c)
                mstore(add(p,96),xor(a,b))
                mstore(add(p,128),xor(a,c))
                mstore(add(p,160),xor(b,c))
            }
            function prepare(wt) {
                for {let i:=16} i {} {
                    i:=sub(i,1)
                    let w:=mload(add(wt,shl(5,i)))
                    let p:=add(wt,mul(576,i))
                    let h:=shr(1,w)
                    cubicPrep(w,p)
                    cubicPrep(h,add(p,192))
                    cubicPrep(xor(w,h),add(p,384))
                }
            }
            function triplePrep(x,p) -> v {
                let a := limb(x,0)
                let b := limb(x,2)
                let c := limb(x,4)
                let i := mulmod(a,mload(p),@M@)
                let j := mulmod(b,mload(add(p,32)),@M@)
                let k := mulmod(c,mload(add(p,64)),@M@)
                let u := mulmod(xor(a,b),mload(add(p,96)),@M@)
                let m := mulmod(xor(a,c),mload(add(p,128)),@M@)
                let r := xor(i,mulmod(xor(b,c),mload(add(p,160)),@M@))
                v := or(and(xor(r,xor(j,k)),@W@),
                      or(shl(2,and(xor(r,u),@W@)),shl(4,and(xor(i,xor(j,m)),@W@))))
            }
    """.replace("@W@", W)
        .replace("@M@", M)
        .replace("@C@", hex(1 << 200))
    )


def _row_loop(base, tile):
    # Sum on each plane separately. The mixed-plane reduction is linear
    # and only needed once per output row. A base-field input has one
    # limb, so its partial products reduce to three scalar multiplications.
    stride, width = (32, 8) if base else (576, 24)
    terms = []
    for i in range(tile):
        p = f"add(p,{i * stride})"
        if base:
            body = f"""
                    let x:=readFold64(tab,src)
                    let u:=limb(x,0)
                    let v:=limb(x,1)
                    let y:=mload({p})
                    let t:=shr(1,y)
                    l:=xor(l,planeScale(u,y))
                    h:=xor(h,planeScale(v,t))
                    m:=xor(m,planeScale(xor(u,v),xor(y,t)))"""
        else:
            body = f"""
                    let x:=readFold192(tab,src)
                    let t:=shr(1,x)
                    l:=xor(l,triplePrep(x,{p}))
                    h:=xor(h,triplePrep(t,add(p,{i * stride + 192})))
                    m:=xor(m,triplePrep(xor(x,t),add(p,{i * stride + 384})))"""
        terms.append(f"{{{body} src:=add(src,{width})}}")
    return f"""
            function {"base" if base else "ext"}Rows(tab,src,out,n) {{
                let wt:=add(tab,65536)
                {"" if base else "prepare(wt)"}
                for {{let end:=add(out,shl(5,n))}} lt(out,end) {{out:=add(out,32)}} {{
                    let l:=0
                    let h:=0
                    let m:=0
                    for {{let p:=wt}} lt(p,add(wt,{16 * stride})) {{p:=add(p,{tile * stride})}} {{
                        {" ".join(terms)}
                    }}
                    mstore(out,combine(l,h,m))
                }}
            }}
    """


def row_loop(base):
    return _row_loop(base, 4)


def source(profile=NORMAL):
    n0, n1, n2 = profile.counts
    size = profile.draws
    total = size + sum(profile.rows)
    return f"""// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
contract P3Fold {{
    fallback() external {{
        assembly ("memory-safe") {{
            if or(callvalue(),iszero(eq(calldatasize(),{total}))) {{ revert(0,0) }}
            {_conversion(profile.fold + 128, True)}
            {arithmetic()}
            {cached_arithmetic()}
            {_packed_selectors(profile)}
            function weights(tab,dst,x) {{
                mstore(dst,1)
                for {{let stride:=32}} lt(stride,512) {{stride:=shl(1,stride)}} {{
                    let t:=readFold192(tab,x)
                    x:=add(x,24)
                    for {{let p:=dst}} lt(p,add(dst,stride)) {{p:=add(p,32)}} {{
                        let a:=mload(p)
                        let b:=times(a,t)
                        mstore(add(p,stride),b)
                        mstore(p,xor(a,b))
                    }}
                }}
            }}
            function planeScale(x,y) -> z {{
                z:=or(f(x,limb(y,0)),or(shl(2,f(x,limb(y,2))),shl(4,f(x,limb(y,4)))))
            }}
            function combine(l,h,m) -> z {{
                let c:=planeScale({hex(1 << 200)},h)
                z:=or(xor(l,c),shl(1,xor(l,m)))
            }}
            {_row_loop(True, 8)}
            {_row_loop(False, 8)}
            // The entry has no ABI decoder. Pinning this address lets
            // every table lookup use a single constant base offset.
            if gt(mload(64),128) {{ revert(0,0) }}
            let out:=128
            let tab:=add(out,{profile.fold})
            let wt:=add(tab,65536)
            initFoldBasis(tab)
            weights(tab,wt,{11 * 24})
            baseRows(tab,{size},out,{n0})
            weights(tab,wt,{17 * 24})
            extRows(tab,{size + n0 * 128},add(out,{n0 * 32}),{n1})
            weights(tab,wt,{23 * 24})
            extRows(tab,{size + n0 * 128 + n1 * 384},add(out,{(n0 + n1) * 32}),{n2})
            selectors(tab)
            return(out,{profile.fold})
        }}
    }}
}}
"""


def compile_fold(compiler=None, profile=NORMAL):
    import json
    import subprocess

    if compiler is None:
        compiler = Path.home() / "Library/Application Support/svm/0.8.30/solc-0.8.30"
    build = {
        "language": "Solidity",
        "sources": {"P3Fold.sol": {"content": source(profile)}},
        "settings": {
            "viaIR": True,
            "optimizer": {"enabled": True, "runs": 10000},
            "evmVersion": "cancun",
            "outputSelection": {"*": {"*": ["evm.bytecode.object"]}},
        },
    }
    output = json.loads(
        subprocess.check_output(
            [compiler, "--standard-json"], input=json.dumps(build).encode()
        )
    )
    if "contracts" not in output:
        raise RuntimeError(output["errors"])
    return bytes.fromhex(
        output["contracts"]["P3Fold.sol"]["P3Fold"]["evm"]["bytecode"]["object"]
    )


if __name__ == "__main__":
    import argparse

    from row_effects import local_osaka, transaction_sender

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", type=Path)
    parser.add_argument("--solc", type=Path, help="solc 0.8.30 executable")
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--rate", type=int, choices=PROFILES, default=NORMAL.rate)
    args = parser.parse_args()
    profile = PROFILES[args.rate]
    n0, n1, _ = profile.counts
    offsets = (768, 768 + n0 * 4, 768 + (n0 + n1) * 4)
    code = compile_fold(args.solc, profile)
    print("creation bytes", len(code))
    if args.emit:
        args.emit.write_bytes(code)
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        address = send(code)["contractAddress"]
        for path in args.paths:
            data = payload(path, (path / "draws.bin").read_bytes(), profile)
            expected = reference(data, profile)
            check_final(path, data, profile)
            got = bytes.fromhex(
                rpc("eth_call", {"to": address, "data": "0x" + data.hex()}, "latest")[
                    2:
                ]
            )
            if got != expected:
                i = (
                    next(
                        i
                        for i, (x, y) in enumerate(zip(got, expected, strict=True))
                        if x != y
                    )
                    // 32
                )
                raise AssertionError(
                    (
                        i,
                        got[32 * i : 32 * i + 32].hex(),
                        expected[32 * i : 32 * i + 32].hex(),
                    )
                )
            gas = int(send(data, address)["gasUsed"], 16)
            print(
                path,
                len(data),
                "receipt",
                gas,
                "above ordinary intrinsic",
                gas - 21000 - 16 * len(data) + 12 * data.count(0),
            )
            for offset in offsets:
                changed = bytearray(data)
                changed[offset] = 255
                send(changed, address, False)
            send(data[:-1], address, False)
        # Boundary indices, all-ones limbs, and zero and one folding
        # challenges exercise cases not expected in ordinary transcripts.
        from random import Random

        rng = Random(124)
        random_data = bytearray(rng.randbytes(profile.draws + sum(profile.rows)))
        for n, d, at in zip(profile.counts, profile.depths, offsets, strict=True):
            for j in range(n):
                ix = (1 << d) - 1 if j == 0 else 0 if j == 1 else rng.randrange(1 << d)
                struct.pack_into(">I", random_data, at + 4 * j, ix)
        for j in (11, 17, 23):
            random_data[24 * j : 24 * (j + 2)] = bytes(24) + (1).to_bytes(24, "little")
        random_data[profile.draws : profile.draws + 128] = bytes([255]) * 128
        random_data[-384:] = bytes([255]) * 384
        got = bytes.fromhex(
            rpc(
                "eth_call", {"to": address, "data": "0x" + random_data.hex()}, "latest"
            )[2:]
        )
        assert got == reference(random_data, profile)
        print("boundary control passed")
