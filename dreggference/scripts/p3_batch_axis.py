"""Check the ordinary-map batch reduction on Osaka using public P3 packets.

Each input directory must contain proof.bin with the 8-byte marker removed
and public.bin from an independent folded wallet. The key is pinned by the
chosen profile and compiler. Optionally reverify the full child separately.
The timed call checks only the public ordinary-map outputs at supplied points.
"""

import argparse
import json
import os
import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from p3_batch_algebra import public_inputs
from p3_fold import pack
from p3_native_air import hash256, key
from p3_native_hiding import data
from p3_native_jaune import compile_programs, schedule
from p3_native_ordinary import compile_map, program, scheduled
from p3_native_trace import Plan
from p3_profile import PROFILES
from row_effects import local_osaka, transaction_sender


def compile_prover(deps, out):
    libs = []
    for name in ("p3_binary_field", "p3_keccak", "p3_symmetric"):
        (lib,) = deps.glob(f"lib{name}-*.rlib")
        libs.extend(["--extern", f"{name}={lib}"])
    subprocess.run(
        [
            "rustc",
            "--edition=2024",
            "-O",
            "-C",
            "target-cpu=native",
            "-C",
            "codegen-units=1",
            "-L",
            f"dependency={deps}",
            *libs,
            Path(__file__).with_suffix(".rs"),
            "-o",
            out,
        ],
        env=dict(os.environ, RUSTUP_TOOLCHAIN="nightly", DSIG_THREADS="2"),
        check=True,
    )


def word(x):
    return x.to_bytes(32, "big")


def unpack(raw):
    rows = {}
    for i in range(192):
        v = pack(1 << i)
        b = 1 << i
        while v:
            bit = v.bit_length()
            if bit not in rows:
                rows[bit] = (v, b)
                break
            vk, bk = rows[bit]
            v ^= vk
            b ^= bk
    out = []
    for j in range(0, len(raw), 32):
        v = int.from_bytes(raw[j : j + 32], "big")
        b = 0
        while v:
            a, c = rows[v.bit_length()]
            v ^= a
            b ^= c
        assert word(pack(b)) == raw[j : j + 32]
        out.append(b)
    return out


def relation():
    ir, c, m, bits = program()
    n = compile_map()[0]
    tape, _, _ = scheduled(ir, n, bits, c, m)
    degrees = [0, 0] + [1] * (n - 2)
    for (inst,) in struct.iter_unpack(">I", ir):
        x, y = degrees[(inst >> 16) & 32767], degrees[inst & 32767]
        degrees.append(x + y if inst >> 31 else max(x, y))
    assert (n, degrees[c], degrees[m], max(degrees)) == (92, 24, 46, 46)
    return ir, c, m, hash256(tape)


def salted_record(vk, stmt, proof):
    """Reference S03 ordinary-map inputs. The remaining opening is checked by the router."""
    if len(stmt) != 352 or len(proof) < 2840:
        raise ValueError("incomplete S03 statement or outer transcript")
    state = hash256(b"DWWP3S03\x04" + vk + stmt + proof[:32])
    pos = 32

    def draw(count=0):
        nonlocal state, pos
        end = pos + count * 24
        state = hash256(b"DWWP3S03\x05" + state + proof[pos:end])
        pos = end
        return state[:24]

    for _ in range(22):
        draw()
    gate = [draw(5 if i == 0 else 3) for i in range(22)]
    gamma = draw(3)
    draw()  # eta
    selector = draw(1)
    wiring = [draw(2) for _ in range(22)]
    assert pos == 2816
    return b"".join(gate + wiring + [selector, gamma]) + stmt


def run(args, tmp):
    root = args.root
    plan = Plan().encode()
    profile = PROFILES[args.rate]
    vk = key(profile, True, salted=args.salted)
    (tmp / "plan.bin").write_bytes(plan)
    records = []
    paths = []
    for i in range(args.count):
        path = root / str(i)
        local = tmp / str(i)
        local.mkdir()
        stmt = (path / "public.bin").read_bytes()
        proof = (path / "proof.bin").read_bytes()
        if (path / "program.bin").exists():
            assert (path / "program.bin").read_bytes() == vk
        for name, raw in [("public", stmt), ("proof", proof), ("program", vk)]:
            (local / f"{name}.bin").write_bytes(raw)
        paths.append(local)
    if args.child:
        subprocess.run(
            [args.child, tmp / "plan.bin", str(args.rate), "1", *paths],
            check=True,
            stdout=subprocess.DEVNULL,
        )
    for path in paths:
        if args.salted:
            records.append(salted_record(vk, (path / "public.bin").read_bytes(),
                                         (path / "proof.bin").read_bytes()))
            continue
        draws = data(path, plan, args.rate, True)
        records.append(
            draws[:528]
            + draws[576:1128]
            + draws[528:552]
            + (path / "public.bin").read_bytes()
        )
    assert len(set(records)) == args.count
    prover = args.exe or tmp / "prove"
    if args.deps:
        compile_prover(args.deps, prover)
    ir, c, m, digest = relation()
    basis = b"".join(word(pack(1 << i)) for i in range(192))
    with local_osaka() as rpc:
        send = transaction_sender(rpc)

        def deploy(code):
            return send(code[0])["contractAddress"]

        def view(addr, raw):
            return bytes.fromhex(
                rpc("eth_call", {"to": addr, "data": "0x" + raw.hex()}, "latest")[2:]
            )

        names = ["P3Wide", "P3NativeOrdinary"]
        book = deploy(compile_programs(names, {"book": schedule(0)[0]})["book"])
        expr = schedule(int(book, 16))[1]
        kernels = compile_programs(
            names,
            {
                k: expr.replace("Ordinary.prog", f"Ordinary.{k}")
                for k in ("prog", "project", "combined")
            },
        )
        direct, prep, last = (
            deploy(kernels[k]) for k in ("prog", "project", "combined")
        )

        def spec(k):
            return f"P3BatchAxis.prog {k} {int.from_bytes(digest, 'big')} {int(prep, 16)} {int(last, 16)}"

        layers = range(1, args.count.bit_length())
        jobs = {f"axis{k}": spec(k) for k in layers}
        for n in (2, 4):
            jobs[f"loop{n}"] = f"P3BatchAxis.repeated {n} {int(direct, 16)}"
        batch = compile_programs(["P3Wide", "P3BatchAxis"], jobs)
        loops = {n: deploy(batch[f"loop{n}"]) for n in (2, 4)}
        baseline = {}
        leaves = []
        fields = []
        fees = []
        for raw in records:
            projected = view(prep, raw)
            expected = b"".join(word(pack(x)) for x in public_inputs(raw)[2:])
            assert projected == expected
            value = view(direct, raw)
            assert value == view(last, projected)
            leaves.append(raw + value)
            fields.append(
                b"".join(x.to_bytes(24, "little") for x in unpack(projected + value))
            )
            fees.append(int(send(raw, direct)["gasUsed"], 16))
        for k in layers:
            n = 1 << k
            contract = batch[f"axis{k}"]
            addr = deploy(contract)
            payload = b"".join(leaves[:n])
            # Four full calls pack into one transaction. Larger groups
            # need several transactions under the Osaka per-call limit.
            chunk = min(n, 4)
            for i in range(0, n, chunk):
                if (i, chunk) not in baseline:
                    block = b"".join(leaves[i : i + chunk])
                    assert view(loops[chunk], block) == word(1)
                    baseline[i, chunk] = int(send(block, loops[chunk])["gasUsed"], 16)
            grouped = sum(baseline[i, chunk] for i in range(0, n, chunk))
            seed = hash256(
                b"DWW/P3/axis/v1".rjust(32, b"\0") + digest + word(n) + payload
            )
            driver = (
                struct.pack(">IIII", n, c, m, len(ir) // 4)
                + ir
                + basis
                + seed
                + b"".join(fields[:n])
            )
            proof = subprocess.run(
                [prover], input=driver, stdout=subprocess.PIPE, check=True
            ).stdout
            assert len(proof) == k * 47 * 32
            packet = payload + proof
            assert view(addr, packet) == word(1)
            fee = int(send(packet, addr)["gasUsed"], 16)
            bad = [packet[:-1], packet + b"\0", leaves[1] + leaves[0] + packet[3040:]]
            for offset in [
                0,
                1104,
                1487,
                1519,
                len(payload) - 1,
                len(payload),
                len(packet) - 1,
            ]:
                b = bytearray(packet)
                b[offset] ^= 1
                bad.append(bytes(b))
            for offset in [1456, len(payload) + 32]:
                b = bytearray(packet)
                b[offset] |= 0x80
                bad.append(bytes(b))
            for x in bad:
                send(x, addr, False)
            print(
                json.dumps(
                    {
                        "children": n,
                        "rate": args.rate,
                        "salted": args.salted,
                        "fullyCheckedOffchain": bool(args.child),
                        "ordinaryStandaloneTotal": sum(fees[:n]),
                        "groupedDirectGas": grouped,
                        "groupedTransactions": n // chunk,
                        "axisGas": fee,
                        "perChild": fee / n,
                        "extraProofBytes": len(proof),
                        "wireBytes": len(packet),
                        "runtimeBytes": len(contract[1]),
                        "rejected": len(bad),
                        "fullPayment": False,
                    }
                ),
                flush=True,
            )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("root", type=Path)
    cli.add_argument("--rate", type=int, choices=(5, 8), default=5)
    cli.add_argument("--count", type=int, choices=(2, 4, 8, 16), default=8)
    cli.add_argument("--child", type=Path)
    cli.add_argument("--salted", action="store_true", help="Replay S03 folded public prefixes")
    group = cli.add_mutually_exclusive_group(required=True)
    group.add_argument("--deps", type=Path)
    group.add_argument("--exe", type=Path)
    args = cli.parse_args()
    if args.salted and args.child:
        cli.error("the standalone child verifier accepts N01 only")
    if not __debug__:
        cli.error("assertions required")
    with TemporaryDirectory() as tmp:
        run(args, Path(tmp))
