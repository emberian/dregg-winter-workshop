"""Bind two sampled operands of the JSP2 bank dot to the verifier inputs.

Input: 13 LE Poly192 row coordinates in natural (high-first) P3 order,
10 LE Poly192 claims in the order A0..A4,B0..B4, 23160 bytes of bank
output, 23344 proof bytes. The caller must authenticate the last two
segments and supply the point and claims checked by the product proof.
Only operand binding is checked. No vault or proof authority.
"""

from pathlib import Path
from random import Random
import argparse
import json
import subprocess

from p3_fold import arithmetic, conversion, mul
from row_effects import local_osaka, transaction_sender
from row_program import sends

ROWS = 571
POINT = 13 * 24
CLAIMS = 10 * 24
BANK = 23160
PROOF = 23344
BANK_AT = POINT + CLAIMS
PROOF_AT = BANK_AT + BANK
LENGTH = PROOF_AT + PROOF
SKIP = (97, 521, 524, 527, 530, 533, 536)
A = tuple(BANK_AT + 40 + 40 * i for i in range(578) if i not in SKIP)
B = tuple(PROOF_AT + offset for offset in sends())
assert len(A) == len(B) == ROWS and max(B) + 40 == LENGTH


def reference(data):
    assert len(data) == LENGTH

    def read(i, n):
        return int.from_bytes(data[i : i + n], "little")

    weights = [1]
    for pos in range(0, POINT, 24):
        x = read(pos, 24)
        nxt = []
        for v in weights:
            high = mul(v, x)
            nxt.extend([v ^ high, high])
        weights = nxt[:ROWS]
    out = []
    for group in (A, B):
        for j in range(5):
            acc = 0
            for at, v in zip(group, weights, strict=True):
                acc ^= mul(read(at + 8 * j, 8), v)
            out.append(acc.to_bytes(24, "little"))
    return b"".join(out)


def static_offsets():
    # Consecutive addresses share a run. Produce byte addresses as EVM
    # words once, including the interleaved product messages.
    atos = []
    for i, seq in enumerate((A, B)):
        first = 0
        for j in range(1, ROWS + 1):
            if j == ROWS or seq[j] != seq[j - 1] + 40:
                dst = 32 * (i * 640 + first)
                size = 32 * (j - first)
                if j - first == 1:
                    atos.append(f"mstore(add(ptr,{dst}),{seq[first]})")
                else:
                    atos.append(f"run(add(ptr,{dst}),{seq[first]},{size})")
                first = j
    return (
        """
    function run(dst,src,n) {
        for {let end:=add(dst,n)} lt(dst,end) {dst:=add(dst,32)} {
            mstore(dst,src)
            src:=add(src,40)
        }
    }
    function offsets(ptr) {
    """
        + "\n".join(atos)
        + """
    }
    """
    )


def source():
    from p3_fold import pack64
    from functools import reduce

    # Use a look-up table for one eight-term row. Each product with a
    # fixed weight is binary linear on one 64-bit input.
    low, bits = 8, 6
    blocks = (ROWS + low - 1) // low
    rem = ROWS % low
    hi_count = 1 << (blocks - 1).bit_length()
    stride = ((64 + bits - 1) // bits) * 32 * (1 << bits)
    k = (low - 1).bit_length()
    top = 13 - k - (hi_count - 1).bit_length()
    tab = 1024
    buffer = tab + 65536 + 32 * low + 32 * hi_count + 40960 + 2048

    def lookup(i, j):
        pos = j * bits
        shift = f"shr({pos - 5},x)" if pos >= 5 else f"shl({5 - pos},x)"
        mask = 32 * ((1 << min(bits, 64 - pos)) - 1)
        return f"mload(add({buffer + i * stride + j * 32 * (1 << bits)},and({shift},{mask})))"

    terms = []
    for i in range(low):
        reads = reduce(
            lambda a, b: f"xor({a},{b})",
            [lookup(i, j) for j in range((64 + bits - 1) // bits)],
        )
        terms.append(
            f"{{let x:=shr(192,calldataload(add(mload(add(addr,{32 * i})),limbOffset))) z:=xor(z,{reads})}}"
        )
    # Powers in wire bit order (LE bytes read by CALLDATALOAD).
    coeff = [
        f"mstore(add(base,{32 * j}),{hex(pack64(1 << (j ^ 56)))})" for j in range(64)
    ]
    stores = " ".join(
        f"mstore(add(add(p,delta),{k}),xor(mload(add(p,{k})),v))"
        for k in range(0, 256, 32)
    )
    return f"""// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
contract P3Inputs {{
 fallback() external {{
  assembly ("memory-safe") {{
    if or(callvalue(), iszero(eq(calldatasize(),{LENGTH}))) {{revert(0,0)}}
    if gt(mload(64),1024) {{revert(0,0)}}
    {conversion(1024)}
    {arithmetic()}
    {static_offsets()}
    function weights(tab,dst,pos,count) {{
        mstore(dst,1)
        for {{let step:=32}} lt(step,mul(32,count)) {{step:=shl(1,step)}} {{
            let x:=readFold192(tab,pos)
            pos:=sub(pos,24)
            for {{let p:=dst}} lt(p,add(dst,step)) {{p:=add(p,32)}} {{
                let v:=mload(p)
                let hi:=times(v,x)
                mstore(p,xor(v,hi))
                mstore(add(p,step),hi)
            }}
        }}
    }}
    function build(buf,lo,base) {{
        {" ".join(coeff)}
        for {{let limit:=add(lo,{32 * low})}} lt(lo,limit) {{lo:=add(lo,32)}} {{
            let y:=mload(lo)
            let pos:=base
            let end:=add(base,2048)
            for {{}} lt(pos,end) {{buf:=add(buf,{32 * (1 << bits)})}} {{
                mstore(buf,0)
                for {{let delta:=32}} and(lt(delta,{32 * (1 << bits)}),lt(pos,end)) {{delta:=shl(1,delta)}} {{
                    let v:=scale64(y,mload(pos))
                    pos:=add(pos,32)
                    for {{let p:=buf}} lt(p,add(buf,delta)) {{p:=add(p,256)}} {{
                        {stores}
                    }}
                }}
            }}
        }}
    }}
    function dot(addr,limbOffset) -> z {{
        {" ".join(terms)}
    }}
    function operand(tab,offset,claim,hi) {{
        for {{let j:=0}} lt(j,40) {{j:=add(j,8)}} {{
            let acc:=0
            for {{let i:=0}} lt(i,{blocks}) {{i:=add(i,1)}} {{
                let y:=dot(add(offset,shl({k + 5},i)),j)
                acc:=xor(acc,times(y,mload(add(hi,shl(5,i)))))
            }}
            if iszero(eq(acc,readFold192(tab,claim))) {{revert(0,0)}}
            claim:=add(claim,24)
        }}
    }}
    let tab:=1024
    let lo:=add(tab,65536)
    let hi:=add(lo,{32 * low})
    let ptr:=add(hi,{32 * hi_count})
    let base:=add(ptr,40960)
    let buf:=add(base,2048)
    initFoldBasis(tab)
    offsets(ptr)
    // Right-pad the last eight-term block using zero out-of-range calldata.
    run(add(ptr,{ROWS * 32}),{LENGTH},{(low - rem) * 32})
    run(add(ptr,{ROWS * 32 + 20480}),{LENGTH},{(low - rem) * 32})
    weights(tab,lo,288,{low})
    weights(tab,hi,{288 - 24 * k},{hi_count})
    // Rows 1024..8191 are zero. All live weights share the first three factors.
    let top:=1
    for {{let i:=0}} lt(i,{top * 24}) {{i:=add(i,24)}} {{
        top:=times(top,xor(1,readFold192(tab,i)))
    }}
    for {{let i:=hi}} lt(i,add(hi,{32 * blocks})) {{i:=add(i,32)}} {{
        mstore(i,times(mload(i),top))
    }}
    build(buf,lo,base)
    operand(tab,ptr,312,hi)
    operand(tab,add(ptr,20480),432,hi)
    mstore(0,1)
    return(0,32)
  }}
 }}
}}
"""


def compile_inputs(compiler=None):
    if compiler is None:
        compiler = Path.home() / "Library/Application Support/svm/0.8.30/solc-0.8.30"
    build = dict(
        language="Solidity",
        sources={"P3Inputs.sol": dict(content=source())},
        settings=dict(
            viaIR=True,
            optimizer=dict(enabled=True, runs=10000),
            evmVersion="cancun",
            outputSelection={"*": {"*": ["evm.bytecode.object"]}},
        ),
    )
    res = json.loads(
        subprocess.check_output(
            [compiler, "--standard-json"], input=json.dumps(build).encode()
        )
    )
    if "contracts" not in res:
        raise RuntimeError(res["errors"])
    return bytes.fromhex(
        res["contracts"]["P3Inputs.sol"]["P3Inputs"]["evm"]["bytecode"]["object"]
    )


def sample():
    data = bytearray(Random(775).randbytes(LENGTH))
    data[POINT:BANK_AT] = reference(data)
    return bytes(data)


def check(datasets, code, negatives=()):
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        addr = send(code)["contractAddress"]
        for negative in negatives:
            bad = negative.read_bytes()
            assert len(bad) == LENGTH
            send(bad, addr, False)
            print("rejected", negative)
        for name, data in datasets:
            assert len(data) == LENGTH
            v = rpc("eth_call", dict(to=addr, data="0x" + data.hex()), "latest")
            assert int(v, 16) == 1
            g = int(send(data, addr)["gasUsed"], 16)
            print(
                name,
                g,
                "gas",
                g - 21000 - len(data) * 16 + 12 * data.count(0),
                "execution",
            )
            for pos in (
                0,
                POINT,
                POINT + 120,
                A[0],
                A[-1] + 39,
                B[0],
                B[520],
                B[-1] + 39,
            ):
                bad = bytearray(data)
                bad[pos] ^= 1
                send(bad, addr, False)
            send(data[:-1], addr, False)
            # Unread fields have their own checks in the parent.
            clean = bytearray(data)
            for i in SKIP:
                clean[BANK_AT + 40 + 40 * i] ^= 1
            clean[BANK_AT] ^= 1
            send(clean, addr)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--negative", type=Path, action="append", default=[])
    cli.add_argument("--emit", type=Path)
    cli.add_argument("--solc", type=Path)
    cli.add_argument("vectors", type=Path, nargs="*")
    args = cli.parse_args()
    code = compile_inputs(args.solc)
    print("creation bytes", len(code))
    if args.emit:
        args.emit.write_bytes(code)
    check(
        [(p.name, p.read_bytes()) for p in args.vectors] or [("synthetic", sample())],
        code,
        args.negative,
    )
