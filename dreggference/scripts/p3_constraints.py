"""Final equations for Plonky3 0d80373 keccak64::witness_commitment.

One initial weighted opening, 17 packed variables, suffix binding, 4/4/4/5
folds, and a single out-of-domain answer at each of three commitments.
The adapter derives the draws, ring-switch sum and weight, and authenticated
fold values and Cantor coordinates. This kernel alone cannot certify a proof.
"""

import argparse
import json
import subprocess
from pathlib import Path

from p3_fold import pack64
from p3_profile import NORMAL
from row_effects import local_osaka, transaction_sender
from tower_fold import M, W

FOLDS = (11, 12, 13, 14, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31)
COUNTS = (43, 31, 22)
DIMS = (13, 9, 5)
SELECTORS = sum(n * d for n, d in zip(COUNTS, DIMS, strict=True))
FOLD_BYTES = (sum(COUNTS) + SELECTORS) * 32


def payload(path, transcript, ring, fold, profile=NORMAL):
    """Trusted derived inputs plus the indicated slices of the original proof."""
    assert (
        len(transcript) == profile.draws
        and len(ring) == 48
        and len(fold) == profile.fold
    )

    def read(name, size):
        data = (path / f"{name}.bin").read_bytes()
        assert len(data) == size
        return data

    ans = b"".join(read(f"tree{j}-ood", 24) for j in range(3))
    sc = b"".join(read(f"pcs-sumcheck{j}", n * 48) for j, n in enumerate((4, 4, 4, 5)))
    return transcript[:768] + ring + ans + sc + read("final-poly", 768) + fold


def basis():
    """For just 94 field conversions the 8 KiB nibble table wins over a byte LUT."""
    tab = bytearray()
    loads = []
    for i in range(16):
        loads.append(f"mload(add(add(tab,{len(tab)}),and(shr({187 + 4 * i},x),480)))")
        for j in range(16):
            tab.extend(pack64(j << ((4 * i) ^ 56)).to_bytes(32, "big"))
    lines = " ".join(f"r:=xor(r,{load})" for load in loads)
    return (
        tab.hex(),
        f"""
            function readFold64(tab,src) -> r {{
                let x:=calldataload(src)
                {lines}
            }}
            function readFold192(tab,src) -> r {{
                r:=or(readFold64(tab,src),or(shl(2,readFold64(tab,add(src,8))),shl(4,readFold64(tab,add(src,16)))))
            }}
    """,
    )


def _constraints_basis():
    """Five-bit slices of the 64-bit binary basis map, little-endian input.

    Keep basis() unchanged for the smaller native gate readers. With the
    larger word count here it pays to trade 5 KiB of code for fewer loads.
    The final slice is four bits. The table starts at a constant scratch
    address above the free memory pointer, guarded before any write.
    """
    base = 0x4800
    tab = bytearray()
    ops = []
    for j in range(0, 64, 5):
        width = min(64 - j, 5)
        mask = 32 * ((1 << width) - 1)
        idx = f"and(shr({187 + j},x),{mask})"
        ops.append(f"r:=xor(r,mload(add({base + len(tab)},{idx})))")
        for v in range(1 << width):
            value = sum(((v >> k) & 1) << ((j + k) ^ 56) for k in range(width))
            tab.extend(pack64(value).to_bytes(32, "big"))
    assert len(tab) == 12800
    return (
        tab.hex(),
        f"""
            function readFold64(src) -> r {{
                let x:=calldataload(src)
                {" ".join(ops)}
            }}
            function readFold192(src) -> r {{
                r:=or(readFold64(src),or(shl(2,readFold64(add(src,8))),shl(4,readFold64(add(src,16)))))
            }}
    """,
    )


def _arithmetic():
    """Cubic-over-quadratic products with parity deferred until recombination."""
    return """
        function limb(a,i) -> v {v:=and(shr(i,a),@W@)}
        function f(a,b) -> v {v:=and(mulmod(a,b,@M@),@W@)}
        function pack(a,b,c,d) -> v {v:=or(or(a,shl(1,b)),or(shl(2,c),shl(3,d)))}
        // Keep parity bits of the raw cubic partials only when needed.
        function tri(x,y) -> l,m,n {
            let a:=limb(x,0)
            let b:=limb(x,2)
            let c:=limb(x,4)
            let d:=limb(y,0)
            let e:=limb(y,2)
            let g:=limb(y,4)
            let i:=mulmod(a,d,@M@)
            let j:=mulmod(b,e,@M@)
            let k:=mulmod(c,g,@M@)
            let r:=xor(i,mulmod(xor(b,c),xor(e,g),@M@))
            l:=xor(r,xor(j,k))
            m:=xor(r,mulmod(xor(a,b),xor(d,e),@M@))
            n:=xor(xor(i,j),mulmod(xor(a,c),xor(d,g),@M@))
        }
        function times(x,y) -> z {
            let x1:=shr(1,x)
            let y1:=shr(1,y)
            let a,b,c:=tri(x,y)
            let d,e,g:=tri(x1,y1)
            let s,t,u:=tri(xor(x,x1),xor(y,y1))
            let v:=or(and(xor(a,mulmod(and(d,@W@),@C@,@M@)),@W@),
                    or(shl(2,and(xor(b,mulmod(and(e,@W@),@C@,@M@)),@W@)),
                       shl(4,and(xor(c,mulmod(and(g,@W@),@C@,@M@)),@W@))))
            let w:=or(and(xor(a,s),@W@),or(shl(2,and(xor(b,t),@W@)),shl(4,and(xor(c,u),@W@))))
            z:=or(v,shl(1,w))
        }
        // In characteristic two all cross terms disappear on squaring.
        // Reduce the high coefficient of y^4 = y^2 + y into both planes.
        function sq(x) -> v {
            let a:=limb(x,0)
            let b:=limb(x,1)
            let c:=limb(x,2)
            let d:=limb(x,3)
            let e:=limb(x,4)
            let g:=limb(x,5)
            let h0:=f(b,b)
            let h1:=f(g,g)
            let h2:=xor(f(d,d),h1)
            let l0:=xor(f(a,a),f(h0,@C@))
            let l1:=xor(f(e,e),f(h1,@C@))
            let l2:=xor(f(c,c),xor(l1,f(xor(h2,h1),@C@)))
            v:=or(pack(l0,h0,l1,h1),or(shl(4,l2),shl(5,h2)))
        }
        function scale(x,k) -> z {
            z:=or(pack(f(limb(x,0),k),f(limb(x,1),k),f(limb(x,2),k),f(limb(x,3),k)),
                  or(shl(4,f(limb(x,4),k)),shl(5,f(limb(x,5),k))))
        }
    """


def source(words=False, profile=NORMAL):
    table, conversion = _constraints_basis()

    # Re-encode raw GF192 once. Packed inputs are six planes of GF32.
    # r[0] names the *last* coordinate, since WHIR binds the suffix first.
    # Layout of calldata:
    # draws[32] || ring[2] || OOD[3] || quadratic messages[34] || final[32]
    # (LE Poly192), then 96 folded values and 948 selector coordinates packed.
    # Only the last 23 draws enter this kernel. In words mode the final
    # 408 bytes give 17 coordinates in natural order and slot 33 is zero.
    # P3Fold maps up to 21 Cantor generators into the GF32 subfield.
    # The selectors are therefore single-plane multipliers. Pair adjacent
    # selector factors: (1 + ax)(1 + by) = 1 + ax + by + (ab)(xy).
    # Cache ab once per challenge pair, and mask parity after combining all 3 terms.
    # The 9-coordinate selector is a suffix of the 13-coordinate one.
    # Pre-split each of six adjacent (a,b,a*b) triples into six groups
    # of three base-field operands, for reuse in both query batches.
    parts = []
    cache = []
    for i in range(6):
        raw = []
        for j, (a, x) in enumerate([("a", "x"), ("b", "y"), ("c", "z")]):
            at = 32 * (3 * i + j)
            cache.append(f"mstore(add(ptr,{at}),limb({a},{i}))")
            raw.append(f"mulmod(mload(add(t,{at})),{x},@M@)")
        parts.append(f"shl({i},and(xor({raw[0]},xor({raw[1]},{raw[2]})),@W@))")
    # At each Cantor coordinate perform the direct monomial recurrence
    # F[2i] + x * F[2i+1]. Unroll the fixed 32-coefficient schedule.
    eval_code = []
    for j in range(5):
        src = "poly" if j == 0 else "buf"
        eval_code.append(f"let q{j}:=calldataload(sub(selector,{32 * (j + 1)}))")
        for i in range(16 >> j):
            a, b = f"mload(add({src},{i * 64}))", f"mload(add({src},{i * 64 + 32}))"
            eval_code.append(f"mstore(add(buf,{i * 32}),xor({a},scale({b},q{j})))")
    script = """
// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
contract P3Constraints {
    fallback() external {
        bytes memory basisTable = hex"@TABLE@";
        assembly ("memory-safe") {
            function must(ok, loc) { if iszero(ok) { mstore(0,loc) revert(0,32) } }
            @WIDE@
            @CONVERSION@

            // A degree-two polynomial is sent as evaluations at 0 and
            // infinity. The omitted value at 1 equals sigma + c0 in GF2.
            function rounds(sigma,r,terms,n) -> s {
                s := sigma
                let limit := add(r,n)
                for {} lt(r,limit) {r:=add(r,32)} {
                    let v := mload(r)
                    let c := mload(add(terms,32))
                    s := xor(mload(terms),times(v,xor(s,xor(c,times(v,c)))))
                    terms := add(terms,64)
                }
            }
            // Pair [z^(2^(n-1)),...,z] with reversed suffix challenges.
            function ood(z,r,n) -> w {
                w := xor(1,xor(z,mload(r)))
                let limit := add(r,n)
                for {r:=add(r,32)} lt(r,limit) {r:=add(r,32)} {
                    z := sq(z)
                    w := times(w,xor(1,xor(z,mload(r))))
                }
            }
            // In reverse order, Horner-batch the in-domain openings.
            // Each selector is product_i (1 + r_i * (1 + W_i(x))).
            function pairTerms(t,coord) -> v {
                let x:=xor(1,calldataload(add(coord,32)))
                let y:=xor(1,calldataload(coord))
                let z:=f(x,y)
                v:=1
                @PAIR@
            }
            function cachePairs(r,ptr) {
                let last:=add(r,512)
                for {let p:=add(r,128)} lt(p,last) {p:=add(p,64)} {
                    let a:=mload(p)
                    let b:=mload(add(p,32))
                    let c:=times(a,b)
                    @CACHE@
                    ptr:=add(ptr,576)
                }
            }
            function batch(alpha,r,n,lastValue,lastPoint,count,pairs) -> ys,ws {
                let ptr:=add(pairs,mul(576,div(n,64)))
                let limit := sub(lastValue,count)
                for {} gt(lastValue,limit) {} {
                    lastValue := sub(lastValue,32)
                    lastPoint := sub(lastPoint,64)
                    let part := pairTerms(pairs,lastPoint)
                    let end := sub(add(r,n),32)
                    for {let t := add(pairs,576)} lt(t,ptr) {t:=add(t,576)} {
                        lastPoint := sub(lastPoint,64)
                        part := times(part,pairTerms(t,lastPoint))
                    }
                    lastPoint := sub(lastPoint,32)
                    part := times(part,xor(1,scale(mload(end),xor(1,calldataload(lastPoint)))))
                    ys := times(alpha,xor(ys,calldataload(lastValue)))
                    ws := times(alpha,xor(ws,part))
                }
            }
            // Suffix fold for the final coefficient table. The STIR
            // constraints evaluate the *coefficient* polynomial, while
            // the last sumcheck evaluates its Boolean multilinear extension.
            function final(poly,buf,r) -> result {
                let v := 0
                for {let j := 0} lt(j,22) {j:=add(j,1)} {
                    let selector := sub(35880,mul(j,160))
                    @EVAL@
                    v:=calldataload(sub(5512,mul(j,32)))
                    must(eq(mload(buf),v),add(100,j))
                }
                for {let n:=512} gt(n,31) {n:=shr(1,n)} {
                    let src:=poly
                    let end:=add(poly,n)
                    let x:=mload(r)
                    for {let dst:=poly} lt(dst,end) {dst:=add(dst,32)} {
                        let a:=mload(src)
                        mstore(dst,xor(a,times(x,xor(a,mload(add(src,32))))))
                        src:=add(src,64)
                    }
                    r:=add(r,32)
                }
                result:=mload(poly)
            }
            must(eq(calldatasize(),35880),1)
            must(lt(mload(64),18432),89)
            mcopy(18432,add(basisTable,32),mload(basisTable))
            let data := add(18432,mload(basisTable))
            let r := add(data,3296)
            for {let i:=9} lt(i,103) {i:=add(i,1)} {
                mstore(add(data,shl(5,i)),readFold192(mul(i,24)))
            }
            @ORDER@
            let alpha := mload(add(data,320))
            let sigma := xor(mload(add(data,1088)),times(alpha,mload(add(data,1024))))
            let weight := xor(ood(mload(add(data,288)),r,544),times(alpha,mload(add(data,1056))))
            cachePairs(r,add(r,2048))
            let terms := add(data,1184)
            sigma := rounds(sigma,r,terms,128)
            @BATCHES@
            sigma := rounds(sigma,add(r,384),add(terms,768),160)
            let value := final(add(data,2272),add(r,544),add(r,384))
            must(eq(sigma,times(weight,value)),2)
            mstore(0,1)
            return(0,32)
        }
    }
}
"""
    order = "\n".join(
        f"mstore(add(r,{i * 32}),mload(add(data,{j * 32})))"
        for i, j in enumerate(FOLDS)
    )
    batches = []
    offset = 2472
    coords = offset + sum(profile.counts) * 32
    for i, (n, k) in enumerate(zip(profile.counts[:2], DIMS[:2], strict=True), 1):
        offset += n * 32
        coords += k * n * 32
        b = 32 * (10 + 6 * i)
        a = i * 128
        batches.append(f"""
            {{
                let u:=mload(add(data,{b}))
                let p:=add(r,{a})
                let y,w:=batch(u,p,{k * 32},{offset},{coords},{n * 32},add(r,{2048 + 1152 * (i - 1)}))
                // Existing claim has coefficient one, OOD uses u, then
                // STIR queries use powers u^2 through u^(query_count+1).
                sigma:=xor(sigma,times(u,xor(mload(add(data,{1088 + 32 * i})),y)))
                weight:=xor(weight,times(u,xor(ood(mload(add(data,{b - 32})),p,{k * 32}),w)))
                sigma:=rounds(sigma,p,add(terms,{a * 2}),128)
            }}""")
    fields = {
        "EVAL": "\n".join(eval_code),
        "PAIR": "\n".join(f"v:=xor(v,{part})" for part in parts),
        "ORDER": order,
        "BATCHES": "\n".join(batches),
        "WIDE": _arithmetic(),
        "CACHE": "\n".join(cache),
        "C": hex(1 << 200),
        "TABLE": table,
        "CONVERSION": conversion,
        "W": W,
        "M": M,
    }
    for name, data in fields.items():
        script = script.replace(f"@{name}@", data)
    if words:
        # Direct initial weight at a 17-coordinate GF192 point. The wire
        # reserves a canonical zero slot where the ring weight used to be.
        script = script.replace("eq(calldatasize(),35880)", "eq(calldatasize(),36288)")
        script = script.replace(
            "let alpha := mload(add(data,320))",
            """
            must(iszero(mload(add(data,1056))),3)
            let h:=1
            for {let i:=0} lt(i,17) {i:=add(i,1)} {
                let z:=readFold192(sub(36264,mul(i,24)))
                h:=times(h,xor(1,xor(z,mload(add(r,shl(5,i))))))
            }
            mstore(add(data,1056),h)
            let alpha := mload(add(data,320))""",
        )
    end = 2472 + profile.fold
    script = script.replace("lt(j,22)", f"lt(j,{profile.counts[2]})")
    script = script.replace(
        "sub(5512,", f"sub({2472 + 32 * (sum(profile.counts) - 1)},"
    )
    for base in (35880, 36288, 36264):
        script = script.replace(str(base), str(end + base - 35880))
    assert "@" not in script
    return script


def compile_solc(solc, words=False):
    obj = json.loads(
        subprocess.check_output(
            [
                str(solc),
                "--via-ir",
                "--optimize",
                "--optimize-runs",
                "10000",
                "--evm-version",
                "cancun",
                "--combined-json",
                "bin,bin-runtime",
                "-",
            ],
            input=source(words=words).encode(),
        )
    )
    (c,) = obj["contracts"].values()
    return bytes.fromhex(c["bin"]), bytes.fromhex(c["bin-runtime"])


def test(args):
    creation, runtime = compile_solc(args.solc, words=args.direct_test)
    if args.emit:
        args.emit.mkdir(exist_ok=True, parents=True)
        (args.emit / "P3Constraints.init.bin").write_bytes(creation)
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        target = send(creation)["contractAddress"]
        print("P3Constraints", len(runtime), "runtime bytes")
        for path in args.fixtures:

            def read(name, path=path):
                return (path / (name + ".bin")).read_bytes()

            data = payload(path, read("draws"), read("ring"), read("fold"))
            if args.direct_test:
                # AS-IF arithmetic test only: force each eq factor = 1
                # except one factor taking the ring weight. The actual
                # direct proof must bind its supplied point independently.
                h = bytearray(data[792:816])
                h[0] ^= 1
                point = bytearray(
                    b"".join(data[24 * i : 24 * i + 24] for i in reversed(FOLDS))
                )
                point[:24] = bytes(a ^ b for a, b in zip(point[:24], h))
                data = data[:792] + bytes(24) + data[816:] + point
            if args.emit:
                (args.emit / (path.name + ".bin")).write_bytes(data)
            result = rpc(
                "eth_call", {"to": target, "data": "0x" + data.hex()}, "latest"
            )
            assert int(result, 16) == 1
            gas = int(send(data, target)["gasUsed"], 16)
            intrinsic = 21000 + len(data) * 16 - data.count(0) * 12
            print(
                path.name,
                "gas",
                gas,
                "floor",
                21000 + len(data) * 40 - data.count(0) * 30,
                "intrinsic",
                intrinsic,
                "above intrinsic",
                gas - intrinsic,
                flush=True,
            )
            changed = [
                216,
                768,
                792,
                816,
                840,
                864,
                888,
                1080,
                1272,
                1464,
                1704,
                2503,
                2503 + 43 * 32,
                2503 + 74 * 32,
                5575,
                35879,
            ]
            if args.direct_test:
                changed += [35880, len(data) - 1]
            for i in changed:
                bad = bytearray(data)
                bad[i] ^= 1
                send(bad, target, False)
            send(data[:-1], target, False)
            send(data + b"\0", target, False)
            print(path.name, len(changed) + 2, "changes refused")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path, nargs="+")
    parser.add_argument("--solc", default="solc")
    parser.add_argument("--emit", type=Path)
    parser.add_argument(
        "--direct-test",
        action="store_true",
        help="test direct point evaluator on synthetic equal-weight point",
    )
    test(parser.parse_args())
