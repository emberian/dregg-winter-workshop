"""Direct payment: evaluate the regular Keccak rows of the wiring matrix.

Compute (offset, weight) for A + gamma B + gamma^2 C on 48 permutation
ports. Cell and gate coordinates are low bit first: 6 bit, 5 lane, 5
round, 6 port. Both halves of the witness feed each gate by XOR, so
the last witness coordinate has coefficient (1+v22)+v22 = 1.

Raw P3NativeRegular fallback input: 22 gate coordinates, 23 witness
coordinates, gamma (24-byte LE Poly192 each), then the 352-byte public
statement. Output: two 32-byte packed WIDE values. The ordinary rows
bind the public words separately. No proof or vault authority here.
"""

from p3_fold import mul, pack
from p3_verifier_cost import adjacent, corr, dest, eq, total
from row_program import RC, RHO


def eval(u, v, gamma, statement=None):
    """Inputs and outputs are native polynomial-basis integers."""
    assert len(u) == 22 and len(v) == 23
    ul, vl = eq(u[6:11]), eq(v[6:11])
    ut, vt = eq(u[11:16]), eq(v[11:16])
    up, vp = eq(u[16:22]), eq(v[16:22])
    uz = eq(u[:6])
    shift = corr(u[:6], v[:6])
    g2 = mul(gamma, gamma)
    present = nxt = offset = 0
    ports = {n: total(mul(up[p], vp[p]) for p in range(n)) for n in (42, 48)}
    for t in range(24):
        n = 42 if t < 12 else 48
        row = mul(ports[n], ut[t])
        present ^= mul(row, vt[t])
        nxt ^= mul(row, vt[t + 1])
        rc = total(x for k, x in enumerate(uz) if RC[t] >> k & 1)
        offset ^= mul(
            mul(ut[t], total(up[:n])), total(ul[:25]) ^ mul(mul(g2, ul[0]), rc)
        )
    cols = [total(vl[x:25:5]) for x in range(5)]
    linear = same = 0
    for i, s in enumerate(RHO):
        k = dest(i)
        h = ul[adjacent(k, -1)] ^ mul(gamma, ul[adjacent(k, -2)] ^ mul(gamma, ul[k]))
        linear ^= mul(
            h,
            mul(vl[i] ^ cols[(i - 1) % 5], shift[s])
            ^ mul(cols[(i + 1) % 5], shift[(s + 1) % 64]),
        )
        same ^= mul(ul[i], vl[i])
    return offset, mul(linear, present) ^ mul(mul(same, shift[0]), mul(g2, nxt))


def source():
    from p3_constraints import basis
    from p3_fold import arithmetic

    table, convert = basis()
    steps = bytearray()
    for i, s in enumerate(RHO):
        k = dest(i)
        steps.extend(
            [
                adjacent(k, -1),
                adjacent(k, -2),
                k,
                (i - 1) % 5,
                (i + 1) % 5,
                s,
                (s + 1) % 64,
            ]
        )
    selected = (0, 1, 3, 7, 15, 31, 63)
    assert all(rc & ~sum(1 << k for k in selected) == 0 for rc in RC)
    # Iota is nonzero at seven positions. Emit its fixed support
    # as XORs of the appropriate full-round and high-round weights.
    expressions = []
    for k, bit in enumerate(selected):
        for first, last, acc in ((0, 12, "lo"), (12, 24, "hi")):
            js = [j for j in range(first, last) if RC[j] >> bit & 1]
            if not js:
                continue
            total = "0"
            for j in js:
                total = f"xor({total},get(ut,{j}))"
            expressions.append(f"{acc}:=xor({acc},times({total},get(bitW,{k})))")
    return (
        """
// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;
contract P3NativeRegular {
    fallback() external {
        bytes memory basisTable=hex"@TABLE@";
        bytes memory steps=hex"@STEPS@";

        assembly ("memory-safe") {
            @ARITH@
            @CONVERT@
            function get(p,i) -> x { x:=mload(add(p,shl(5,i))) }
            function eqs(p,n,dst) {
                mstore(dst,1)
                let step:=32
                for {} n {n:=sub(n,1)} {
                    let t:=mload(p)
                    for {let i:=dst} lt(i,add(dst,step)) {i:=add(i,32)} {
                        let x:=mload(i)
                        let y:=times(x,t)
                        mstore(i,xor(x,y))
                        mstore(add(i,step),y)
                    }
                    p:=add(p,32)
                    step:=shl(1,step)
                }
            }
            // All shift weights C(s)=sum_z U(z+s mod 64) V(z).
            // Appending a low bit turns old shift j into 2j,2j+1.
            // At odd distance the unequal case can propagate a carry.
            function shifts(u,v,scratch,out) {
                let d:=xor(get(u,5),get(v,5))
                mstore(scratch,xor(1,d))
                mstore(add(scratch,32),d)
                let src:=scratch
                let dst:=out
                let step:=64
                for {let i:=5} i {} {
                    i:=sub(i,1)
                    let a:=get(u,i)
                    let b:=get(v,i)
                    let carry:=times(b,xor(1,a))
                    let p:=dst
                    for {let j:=0} lt(j,step) {j:=add(j,32)} {
                        let x:=mload(add(src,j))
                        let y:=mload(add(src,and(add(j,32),sub(step,1))))
                        let e:=times(x,xor(a,b))
                        mstore(p,xor(x,e))
                        mstore(add(p,32),xor(e,times(carry,xor(x,y))))
                        p:=add(p,64)
                    }
                    let temp:=dst
                    dst:=src
                    src:=temp
                    step:=shl(1,step)
                }
            }
            // sum_p U(p) V(p) for p<42 and p<48. The latter admits
            // the six 12-round ports, which start on global round 12.
            function ports(u,v) -> full,all {
                let e0:=xor(1,xor(mload(u),mload(v)))
                let e:=e0
                for {let i:=1} lt(i,3) {i:=add(i,1)} {
                    e:=times(e,xor(1,xor(get(u,i),get(v,i))))
                }
                let ex3:=times(e,xor(1,xor(get(u,3),get(v,3))))
                let ex4:=times(ex3,xor(1,xor(get(u,4),get(v,4))))
                let early:=times(ex4,times(xor(1,get(u,5)),xor(1,get(v,5))))
                let late:=times(times(get(u,5),get(v,5)),times(xor(1,get(u,4)),xor(1,get(v,4))))
                all:=xor(early,times(ex3,late))
                let extra:=times(e0,times(get(u,3),get(v,3)))
                for {let j:=1} lt(j,3) {j:=add(j,1)} {
                    extra:=times(extra,times(xor(1,get(u,j)),xor(1,get(v,j))))
                }
                full:=xor(early,times(late,xor(extra,times(e,times(xor(1,get(u,3)),xor(1,get(v,3)))))))
            }
            // Only lane-zero round-constant bits 0,1,3,7,15,31,63
            // are ever set. At position 2^j-1 all bits below j are one.
            function iotas(u,ut,bitW) -> lo,hi {
                let p:=1
                mstore(add(bitW,192),1)
                for {let i:=1} lt(i,7) {i:=add(i,1)} {
                    p:=times(p,get(u,sub(i,1)))
                    mstore(add(bitW,shl(5,i)),p)
                }
                p:=1
                for {let i:=6} gt(i,1) {} {
                    i:=sub(i,1)
                    p:=times(p,xor(1,get(u,i)))
                    mstore(add(bitW,shl(5,i)),times(p,get(bitW,i)))
                }
                mstore(bitW,times(p,xor(1,mload(u))))
                lo:=0
                hi:=0
                @IOTA@
            }
            function constantPart(u,ul,g2,base) -> h {
                let lanes:=0
                for {let i:=0} lt(i,25) {i:=add(i,1)} { lanes:=xor(lanes,get(ul,i)) }
                let allU:=xor(1,times(get(u,21),get(u,20)))
                let shortU:=times(times(get(u,21),xor(1,get(u,20))),
                    times(get(u,19),xor(1,times(xor(1,get(u,18)),xor(1,get(u,17))))))
                let loU:=xor(allU,shortU)
                let roundLo:=times(xor(1,get(u,15)),xor(1,times(get(u,13),get(u,14))))
                let roundHi:=xor(roundLo,xor(1,times(get(u,14),get(u,15))))
                eqs(add(u,352),5,base)
                let lo,hi:=iotas(u,base,add(base,1024))
                let r:=times(g2,mload(ul))
                h:=xor(times(loU,xor(times(lanes,roundLo),times(r,lo))),
                       times(allU,xor(times(lanes,roundHi),times(r,hi))))
            }
            // Group 24 rounds into six aligned blocks of four.
            // The next-row contribution either stays in a block or
            // increments the upper three bits via a low-bit carry.
            function rounds(u,v,base) -> present,nxt {
                let full,all:=ports(add(u,512),add(v,512))
                u:=add(u,352)
                v:=add(v,352)
                let other:=add(base,256)
                eqs(add(u,64),3,base)
                eqs(add(v,64),3,other)
                for {let j:=0} lt(j,6) {j:=add(j,1)} {
                    if eq(j,3) {full:=all}
                    let p:=times(full,get(base,j))
                    present:=xor(present,times(p,get(other,j)))
                    nxt:=xor(nxt,times(p,get(other,add(j,1))))
                }
                let u0:=mload(u)
                let u1:=get(u,1)
                let v0:=mload(v)
                let v1:=get(v,1)
                let eq1:=xor(1,xor(u1,v1))
                let carry:=times(u0,xor(1,v0))
                let same:=times(eq1,xor(1,xor(u0,v0)))
                let inc:=xor(times(eq1,times(xor(1,u0),v0)),times(carry,times(xor(1,u1),v1)))
                let wrap:=times(carry,times(u1,xor(1,v1)))
                nxt:=xor(times(nxt,wrap),times(present,inc))
                present:=times(present,same)
            }
            function lanesAt(ul,vl,corr,cols,gamma,desc) -> linear,same {
                for {let j:=0} lt(j,5) {j:=add(j,1)} {
                    let v:=0
                    for {let i:=j} lt(i,25) {i:=add(i,5)} {v:=xor(v,get(vl,i))}
                    mstore(add(cols,shl(5,j)),v)
                }
                for {let i:=0} lt(i,25) {i:=add(i,1)} {
                    let d:=mload(add(desc,mul(i,7)))
                    let w:=xor(get(ul,byte(0,d)),times(gamma,xor(get(ul,byte(1,d)),times(gamma,get(ul,byte(2,d))))))
                    let a:=times(xor(get(vl,i),get(cols,byte(3,d))),get(corr,byte(5,d)))
                    let b:=times(get(cols,byte(4,d)),get(corr,byte(6,d)))
                    linear:=xor(linear,times(w,xor(a,b)))
                    same:=xor(same,times(get(ul,i),get(vl,i)))
                }
            }
            if iszero(eq(calldatasize(),1456)) {revert(0,0)}
            let u:=mload(64)
            let v:=add(u,704)
            for {let i:=0} lt(i,46) {i:=add(i,1)} {
                mstore(add(u,shl(5,i)),readFold192(add(basisTable,32),mul(24,i)))
            }
            let gamma:=get(u,45)
            let g2:=times(gamma,gamma)
            let ul:=add(u,1472)
            let vl:=add(ul,1024)
            eqs(add(u,192),5,ul)
            eqs(add(v,192),5,vl)
            let scratch:=add(vl,1024)
            let h:=constantPart(u,ul,g2,scratch)
            let present,nxt:=rounds(u,v,scratch)
            let corr:=add(scratch,2048)
            shifts(u,v,scratch,corr)
            let linear,same:=lanesAt(ul,vl,corr,scratch,gamma,add(steps,32))
            let weight:=xor(times(present,linear),times(nxt,times(g2,times(same,mload(corr)))))
            mstore(0,h)
            mstore(32,weight)
            return(0,64)
        }
    }
}
""".replace("@TABLE@", table)
        .replace("@STEPS@", steps.hex())
        .replace("@IOTA@", "\n".join(expressions))
        .replace("@ARITH@", arithmetic())
        .replace("@CONVERT@", convert)
    )


def encode(u, v, gamma, statement):
    assert len(statement) == 352
    return b"".join(x.to_bytes(24, "little") for x in [*u, *v, gamma]) + statement


def reference(raw):
    assert len(raw) == 1456
    return eval(*decode(raw))


def decode(raw):
    assert len(raw) == 1456
    xs = [int.from_bytes(raw[i : i + 24], "little") for i in range(0, 46 * 24, 24)]
    return xs[:22], xs[22:45], xs[45], raw[46 * 24 :]


def test_vectors(metadata=None):
    from random import Random

    rng = Random(23774)

    def point(n, offset):
        return [(offset >> i) & 1 for i in range(n)]

    if metadata is not None:
        m = metadata.read_bytes()
        assert len(m) == 53 * 24
        d = m[:528] + m[576:1128] + m[528:552] + bytes(352)
        assert reference(d) == tuple(
            int.from_bytes(m[p : p + 24], "little") for p in (1128, 1152)
        )
        yield d
    yield rng.randbytes(1456)
    yield rng.randbytes(1456)
    yield bytes([255]) * 1456
    # Boundary controls: active/inactive ports, first and final rounds,
    # the 12-round boundary, padding lanes and the top witness share.
    for p, t, j, k in [
        (0, 0, 0, 0),
        (41, 23, 24, 63),
        (42, 11, 0, 1),
        (42, 12, 0, 7),
        (47, 23, 0, 63),
        (48, 12, 0, 1),
        (1, 24, 0, 0),
        (0, 1, 25, 0),
        (0, 0, 31, 63),
    ]:
        gate = (p << 16) + (t << 11) + (j << 6) + k
        g = rng.getrandbits(192)
        active = p < 48 and t < 24 and (p < 42 or t >= 12) and j < 25
        h = (1 ^ (mul(g, g) if j == 0 and RC[t] >> k & 1 else 0)) if active else 0
        w = mul(g, g) if active else 0
        for share in (0, 1):
            sample = encode(
                point(22, gate),
                point(23, (gate + 2048) % (1 << 22) + (share << 22)),
                g,
                bytes(352),
            )
            assert reference(sample) == (h, w)
            yield sample


def crosscheck(dense, data):
    import subprocess

    from p3_native_trace import Plan

    # Independent control: evaluate all 3 affine forms of 1,728,000
    # active Boolean gates at each non-Boolean point through Plan::forms.
    payload = Plan().encode() + b"".join(data)
    out = subprocess.check_output([dense], input=payload)
    assert len(out) == len(data) * 48
    for i, case in enumerate(data):
        assert out[48 * i : 48 * i + 48] == b"".join(
            v.to_bytes(24, "little") for v in reference(case)
        )
    print("dense gate scan agreed", len(data))


def run(code, vectors):
    from row_effects import local_osaka, transaction_sender

    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        target = send(code)["contractAddress"]
        for n, raw in enumerate(vectors):
            expected = b"".join(pack(x).to_bytes(32, "big") for x in reference(raw))
            result = bytes.fromhex(
                rpc("eth_call", {"to": target, "data": "0x" + raw.hex()}, "latest")[2:]
            )
            assert expected == result, (n, expected, result)
            if n == 0:
                gas = int(send(raw, target)["gasUsed"], 16)
                intrinsic = 21000 + 16 * len(raw) - 12 * raw.count(0)
                print("receipt", gas, "execution", gas - intrinsic)
                for bad in [raw[:-1], raw + b"\0"]:
                    send(bad, target, False)
        print("regular wiring cases matched", len(vectors), "two size changes refused")


if __name__ == "__main__":
    import argparse
    import os
    import subprocess
    from pathlib import Path
    from tempfile import TemporaryDirectory

    from p3_decision import solc

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--meta", type=Path, help="wire-meta.bin from direct wire prover")
    cli.add_argument(
        "--rlib", type=Path, help="warm libp3_binary_field.rlib for dense control"
    )
    cli.add_argument(
        "--solc",
        type=Path,
        default=Path.home() / "Library/Application Support/svm/0.8.30/solc-0.8.30",
    )
    cli.add_argument("--emit", type=Path, help="new path for EVM creation code")
    cli.add_argument(
        "--oracle", type=Path, help="warm compiled p3_native_regular.rs test program"
    )
    args = cli.parse_args()
    if not __debug__:
        cli.error("tests require assertions")
    cases = list(test_vectors(args.meta))
    if args.rlib:
        with TemporaryDirectory() as tmp:
            exe = Path(tmp) / "dense"
            lib = args.rlib.resolve()
            subprocess.run(
                [
                    "rustc",
                    "--edition=2024",
                    "-Ctarget-cpu=native",
                    "-Ccodegen-units=1",
                    "-O",
                    "-L",
                    f"dependency={lib.parent}",
                    "--extern",
                    f"p3_binary_field={lib}",
                    Path(__file__).with_suffix(".rs"),
                    "-o",
                    exe,
                ],
                check=True,
                env=dict(os.environ, DSIG_THREADS="2"),
            )
            crosscheck(exe, cases[:4])
    if args.oracle:
        crosscheck(args.oracle, cases[:4])
    init = solc(source(), args.solc)
    run(init, cases)
    if args.emit:
        with args.emit.open("xb") as f:
            f.write(init)
