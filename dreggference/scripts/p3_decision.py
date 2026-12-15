"""One-call local check of a committed GF320 product table with Plonky3 WHIR.

No root, transcript challenge, row sample or opening value is pinned in
the deployment. The module addresses and proof profile are fixed. This
alone does not bind a table to the computation an application requested.
"""

import argparse
import json
import os
import shutil
import subprocess
import sys
from itertools import pairwise
from pathlib import Path
from tempfile import TemporaryDirectory

import p3_merkle
import p3_products
import p3_transcript
from p3_profile import PROFILES
from row_effects import local_osaka, sig, transaction_sender, word

LEAN = p3_products.LEAN
KERNELS = ("products", "transcript", "merkle", "ring", "fold", "constraints")


def solc(src, executable):
    cmd = [
        executable,
        "--via-ir",
        "--optimize",
        "--optimize-runs",
        "10000",
        "--evm-version",
        "cancun",
        "--combined-json",
        "bin,bin-runtime",
        "-",
    ]
    compiled = json.loads(subprocess.check_output(cmd, input=src.encode()))["contracts"]
    (contract,) = compiled.values()
    assert len(contract["bin-runtime"]) <= 2 * 24576
    return bytes.fromhex(contract["bin"])


def modules(tmp, compiler, warm, mode, profile, dot=False):
    # Warm files can be explicitly selected by developers during a run.
    # The reproducible default emits each component from the checked-out source.
    def module(name):
        if mode == "words" and name == "ring":
            return None
        key = name + "-dot" if dot and name == "products" else name
        if mode == "words" and name in ("transcript", "constraints"):
            key += "-words"
        if mode == "folded" and name == "ring":
            key += "-folded"
        if profile.rate != 5 and name not in ("products", "ring"):
            key += f"-r{profile.rate}"
        if warm and (warm / (key + ".bin")).exists():
            return (warm / (key + ".bin")).read_bytes()
        if name == "products":
            return p3_products.emit(tmp, dot)
        if name == "merkle":
            p3_merkle.emit(tmp, profile)
            return (tmp / "P3Merkle.init.bin").read_bytes()
        if name == "transcript":
            return solc(
                p3_transcript.source(words=mode == "words", profile=profile), compiler
            )
        if name == "ring":
            import p3_ring

            return solc(p3_ring.source(folded=mode == "folded"), compiler)
        if name == "fold":
            import p3_fold

            return solc(p3_fold.source(profile=profile), compiler)
        if name == "constraints":
            import p3_constraints

            return solc(
                p3_constraints.source(words=mode == "words", profile=profile), compiler
            )
        raise ValueError(name)

    return [module(n) for n in KERNELS]


def emit(tmp, addresses, mode, profile, dot=False):
    src = (LEAN / "Dreggference/Evm/P3Decision.lean").read_text()
    path = tmp / "EmitDecision.lean"
    params = ", ".join(
        map(str, [profile.depths[0], *profile.counts, *[int(a, 16) for a in addresses]])
    )
    path.write_text(
        src
        + f"""
open Dreggference.Evm

def main (args : List String) : IO Unit := do
  let dir := args.head!
  let modules : P3Decision.Modules := ⟨.{mode}, {str(dot).lower()}, {params}⟩
  for (name,profile) in [("decision",false),("meter",true)] do
    let prog := P3Decision.prog modules profile
    let bytes ← match prog.compile with
      | .ok code => pure code
      | .error msg => throw (IO.userError msg)
    let .ok init := wrapCreationBytecode bytes | throw (IO.userError "invalid init")
    IO.println s!"{{name}} {{bytes.size}} bytes"
    IO.FS.writeBinFile s!"{{dir}}/{{name}}.init.bin" init
"""
    )
    subprocess.run(
        ["lake", "env", "lean", "-j1", "-s65536", "--run", path, tmp],
        cwd=LEAN,
        env=dict(os.environ, LEAN_NUM_THREADS="1"),
        check=True,
        stdout=sys.stderr,
    )
    return [(tmp / (n + ".init.bin")).read_bytes() for n in ("decision", "meter")]


def encode(path, rpc, mode, profile, dot=False):
    def read(part):
        return (path / (part + ".bin")).read_bytes()

    subject = (
        bytes.fromhex(rpc("web3_sha3", "0x" + read("packet").hex())[2:])
        if rpc
        else bytes(32)
    )
    raw = bytearray(
        sig("checkedDotPoint()" if dot else "verifyProductTable()")
        + subject
        + read("tree0-root")
        + read("sumcheck")
    )
    assert len(raw) == 1364
    assert b"\x01" + read("tree0-root") == read("root")
    offsets = {
        "selector": 0,
        "subject": 4,
        "root": 36,
        "first_round": 68,
        "first_open": 68 + 936,
    }
    if dot:
        offsets["total"] = len(raw)
        raw.extend(read("packet")[-40:])
    # Drop the original root and the high point. Both are already bound.
    # Do not read the host's point/value/challenge/index oracle files.
    for name, size in p3_transcript.WIRE[2:]:
        if mode == "words" and name == "tensor":
            continue
        data = read(name)
        assert len(data) == size
        offsets[name] = len(raw)
        raw.extend(data)
    if mode == "folded":
        if (path / "ring-advice.bin").exists():
            advice = read("ring-advice")
        else:
            import p3_ring

            draws = p3_transcript.replay(p3_transcript.payload(path), profile=profile)
            advice = p3_ring.advice(path, draws)
        assert len(advice) == 3624
        offsets["ring-advice"] = len(raw)
        raw.extend(advice)
    assert len(raw) == {"words": 3084, "bits": 4620, "folded": 8244}[mode] + 40 * int(
        dot
    )
    rows = len(raw)
    for i, size in enumerate(profile.rows):
        data = read(f"tree{i}-rows")
        assert len(data) == size
        offsets[f"rows{i}"] = len(raw)
        raw.extend(data)
    assert len(raw) == rows + sum(profile.rows)
    for i in range(3):
        offsets[f"boundary{i}"] = len(raw)
        raw.extend(read(f"tree{i}-siblings"))
    return bytes(raw), offsets


def invalid(data, sections):
    for name, pos in sections.items():
        raw = bytearray(data)
        raw[pos] ^= 1
        yield name, bytes(raw)
    yield "truncated", data[:-1]
    yield "trailing", data + bytes(32)
    i = sections["rows0"]
    if data[i : i + 128] != data[i + 128 : i + 256]:
        yield (
            "swap",
            data[:i] + data[i + 128 : i + 256] + data[i : i + 128] + data[i + 256 :],
        )


def exercise(tmp, paths, init, negative, mode, profile, dot):
    with local_osaka() as rpc:
        send = transaction_sender(rpc)

        def deploy(code):
            if code is None:
                return "0x0"
            receipt = send(code)
            addr = receipt["contractAddress"]
            assert rpc("eth_getCode", addr, "latest") != "0x"
            return addr

        modules = list(map(deploy, init))
        decision, meter = map(deploy, emit(tmp, modules, mode, profile, dot))
        packets = [encode(path, rpc, mode, profile, dot) for path in paths]

        def call(to, data):
            result = rpc(
                "eth_call",
                {"to": to, "data": "0x" + data.hex(), "gas": hex(2**24)},
                "latest",
            )
            return bytes.fromhex(result[2:])

        for path, (data, fields) in zip(paths, packets, strict=True):
            marks = call(meter, data)
            assert len(marks) == 32 * 7
            marks = [
                int.from_bytes(marks[i : i + 32], "big") for i in range(0, 224, 32)
            ]
            assert call(decision, data) == (
                (path / "point.bin").read_bytes()[:312] if dot else word(1)
            )
            receipt = send(data, decision)
            gas = int(receipt["gasUsed"], 16)
            tokens = 4 * len(data) - 3 * data.count(0)
            assert 21000 + 10 * tokens <= gas <= 2**24
            refused = []
            if negative:
                cases = list(invalid(data, fields))
                for other, _ in packets:
                    if other != data:
                        cases.append(("substituted-pcs", data[:1364] + other[1364:]))
                for name, bad in cases:
                    r = send(bad, decision, False)
                    assert int(r["gasUsed"], 16) < 2**24, name
                    refused.append(name)
            print(
                json.dumps(
                    {
                        "mode": mode,
                        "dot": dot,
                        "rate": profile.rate,
                        "fixture": path.name,
                        "gas": gas,
                        "bytes": len(data),
                        "zeros": data.count(0),
                        "floor": 21000 + 10 * tokens,
                        "intrinsic": 21000 + 4 * tokens,
                        "execution": dict(
                            zip(
                                KERNELS,
                                [a - b for a, b in pairwise(marks)],
                                strict=True,
                            )
                        ),
                        "refused": refused,
                    }
                ),
                flush=True,
            )


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("fixtures", type=Path, nargs="+")
    ap.add_argument("--rate", type=int, choices=PROFILES, default=5)
    ap.add_argument("--mode", choices=["bits", "folded", "words"], default="bits")
    ap.add_argument("--warm", type=Path)
    ap.add_argument(
        "--solc",
        type=Path,
        default=shutil.which("solc")
        or Path.home() / "Library/Application Support/svm/0.8.30/solc-0.8.30",
    )
    ap.add_argument("--dot", action="store_true")
    ap.add_argument("--negative", action="store_true")
    args = ap.parse_args()
    if args.dot and (args.mode != "words" or args.rate != 8):
        ap.error("the native dot uses --mode words --rate 8")
    if not __debug__:
        ap.error("run with Python assertions enabled")
    with TemporaryDirectory() as directory:
        tmp = Path(directory)
        profile = PROFILES[args.rate]
        code = modules(tmp, args.solc, args.warm, args.mode, profile, args.dot)
        exercise(tmp, args.fixtures, code, args.negative, args.mode, profile, args.dot)
