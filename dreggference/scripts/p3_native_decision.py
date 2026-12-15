"""One-call Poly192 opening of a 23-variable Boolean commitment on Osaka.

The caller supplies root || point || value and must bind all three to its
own relation. This local experiment grants no authority to spend. The base
Boolean commitment is transparent, without a joint hiding argument.

Run after p3_native_pcs.py on a fixture with the matching log inverse rate.
The optional --folded mode adds six Frobenius line checks and their 3,624 B
of advice. It needs its own security analysis. Supply a matching local
ring-advice.bin in the fixture, or the host helper derives it on demand.

Examples:
  python3 -B p3_native_decision.py /path/to/fixture5 --rate 5 --negative
  python3 -B p3_native_decision.py /path/to/fixture8 --rate 8 --folded --negative
Use --warm and --emit with a directory of compatible module creation bytes.
The five modules are deployed in KERNELS order, including a constructor
argument derived from the first deployment. The decision is specialized
to those addresses. Compile again for a different deployment order.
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

import p3_constraints
import p3_fold
import p3_merkle
import p3_native_pcs
import p3_native_ring
from p3_decision import LEAN, invalid, solc
from p3_profile import PROFILES
from p3_transcript import WIRE
from row_effects import local_osaka, transaction_sender, word

KERNELS = ("ring", "transcript", "merkle", "fold", "constraints")
ORDER = ("transcript", "ring", "merkle", "fold", "constraints")
SOLC = (
    shutil.which("solc")
    or Path.home() / "Library/Application Support/svm/0.8.30/solc-0.8.30"
)


def names(profile, folded):
    rate = "" if profile.rate == 5 else f"-r{profile.rate}"
    return [
        "native-ring" + ("-folded" if folded else ""),
        "native-transcript" + rate,
        "merkle" + rate,
        "fold" + rate,
        "constraints" + rate,
    ]


def modules(profile, folded=False, warm=None, compiler=None):
    """Return the five unlinked creation programs, ring before transcript."""
    compiler = compiler or SOLC

    def module(kind, key):
        path = Path(warm) / (key + ".bin") if warm else None
        if path and path.is_file():
            return path.read_bytes()
        if kind == "ring":
            return solc(p3_native_ring.source(folded), compiler)
        if kind == "transcript":
            return solc(p3_native_pcs.source(profile), compiler)
        if kind == "merkle":
            with TemporaryDirectory() as tmp:
                p3_merkle.emit(Path(tmp), profile)
                return (Path(tmp) / "P3Merkle.init.bin").read_bytes()
        if kind == "fold":
            return solc(p3_fold.source(profile=profile), compiler)
        return solc(p3_constraints.source(profile=profile), compiler)

    return [module(k, n) for k, n in zip(KERNELS, names(profile, folded), strict=True)]


def deploy(rpc, send, init):
    """Link the immutable low-weight oracle to the same ring as the decision."""
    addresses = []
    for k, code in zip(KERNELS, init, strict=True):
        if k == "transcript":
            code += word(int(addresses[0], 16))
        address = send(code)["contractAddress"]
        assert rpc("eth_getCode", address, "latest") != "0x"
        addresses.append(address)
    return addresses


def emit(addresses, profile, folded=False):
    """Compile address-specialized (decision, profiling) creation code."""
    assert len(addresses) == len(KERNELS)
    params = ", ".join(
        map(
            str,
            [
                profile.depths[0],
                *profile.counts,
                *(int(a, 16) if isinstance(a, str) else a for a in addresses),
            ],
        )
    )
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        path = root / "EmitNative.lean"
        src = (LEAN / "Dreggference/Evm/P3NativePCS.lean").read_text()
        path.write_text(
            src
            + f"""
open Dreggference.Evm

def main (args : List String) : IO Unit := do
  let dir := args.head!
  let m : P3NativePCS.Modules := ⟨{str(folded).lower()}, {params}⟩
  for (name,profile) in [("decision",false),("meter",true)] do
    let prog := P3NativePCS.prog m profile
    let bytes ← match prog.compile with
      | .ok code => pure code
      | .error msg => throw (IO.userError msg)
    let .ok init := wrapCreationBytecode bytes | throw (IO.userError "invalid init")
    IO.println s!"{{name}} {{bytes.size}} bytes"
    IO.FS.writeBinFile s!"{{dir}}/{{name}}.bin" init
"""
        )
        subprocess.run(
            ["lake", "env", "lean", "-j1", "-s65536", "--run", path, root],
            cwd=LEAN,
            env=dict(os.environ, LEAN_NUM_THREADS="1"),
            check=True,
            stdout=sys.stderr,
        )
        return tuple((root / (n + ".bin")).read_bytes() for n in ("decision", "meter"))


def encode(path, profile, folded=False, advice_exe=None):
    """Read a p3_native_pcs export. No host challenges or indices on wire."""
    path = Path(path)
    data = bytearray()
    offsets = {}

    def add(key, width, part=None, raw=None):
        if raw is None:
            raw = (path / ((part or key) + ".bin")).read_bytes()
        if width is not None and len(raw) != width:
            raise ValueError(f"wrong {key} width")
        offsets[key] = len(data)
        data.extend(raw)

    add("tree0-root", 32)
    add("point", 552)
    offsets["point-low"] = 440
    for i in range(1, 23):
        if i != 17:
            offsets[f"point-{i}"] = 32 + i * 24
    add("value", 24)
    for name, width in WIRE[2:]:
        add(name, width)
    assert len(data) == 3864
    if folded:
        advice = None
        if not (path / "ring-advice.bin").exists():
            draws = p3_native_pcs.replay(
                bytes(data[:584] + data[608:]), profile=profile
            )
            advice = p3_native_ring.advice(path, draws, advice_exe)
        add("ring-advice", 3624, raw=advice)
    for i, width in enumerate(profile.rows):
        add(f"rows{i}", width, f"tree{i}-rows")
    for i in range(3):
        add(f"boundary{i}", None, f"tree{i}-siblings")
    if (path / "root.bin").is_file():
        root = (path / "root.bin").read_bytes()
        if root not in (bytes(data[:32]), b"\x01" + bytes(data[:32])):
            raise ValueError("fixture root differs from initial tree")
    return bytes(data), offsets


def run(paths, profile, folded, warm, out, negative, compiler):
    init = modules(profile, folded, warm, compiler)
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        addresses = deploy(rpc, send, init)
        decision, meter = emit(addresses, profile, folded)
        target = send(decision)["contractAddress"]
        profiler = send(meter)["contractAddress"]

        def view(addr, data):
            answer = rpc(
                "eth_call",
                {"to": addr, "data": "0x" + data.hex(), "gas": hex(2**24)},
                "latest",
            )
            return bytes.fromhex(answer[2:])

        def save(key, code):
            if out:
                out.mkdir(parents=True, exist_ok=True)
                dest = out / (key + ".bin")
                if dest.exists():
                    assert dest.read_bytes() == code, dest
                else:
                    with dest.open("xb") as f:
                        f.write(code)

        for key, code in zip(names(profile, folded), init, strict=True):
            save(key, code)
        prefix = f"native-{profile.rate}-{'folded' if folded else 'direct'}"
        save(prefix + "-decision", decision)
        save(prefix + "-meter", meter)
        digest = rpc("web3_sha3", "0x" + decision.hex())
        packets = [encode(path, profile, folded) for path in paths]
        for path, (data, offsets) in zip(paths, packets, strict=True):
            marks = view(profiler, data)
            assert len(marks) == 192
            stages = dict(
                zip(
                    ORDER,
                    (
                        a - b
                        for a, b in pairwise(
                            int.from_bytes(marks[i : i + 32], "big")
                            for i in range(0, 192, 32)
                        )
                    ),
                    strict=True,
                )
            )
            assert view(target, data) == word(1)
            receipt = send(data, target)
            gas = int(receipt["gasUsed"], 16)
            tokens = 4 * len(data) - 3 * data.count(0)
            floor = 21000 + tokens * 10
            assert floor <= gas <= 2**24
            rejected = []
            if negative:
                controls = list(invalid(data, offsets))
                for other, _ in packets:
                    if other != data:
                        controls.append(
                            ("opening substitution", data[:608] + other[608:])
                        )
                for name, bad in controls:
                    r = send(bad, target, False)
                    assert int(r["gasUsed"], 16) < 2**24, name
                    rejected.append(name)
            save(prefix + "-" + path.name, data)
            print(
                json.dumps(
                    {
                        "fixture": path.name,
                        "logRate": profile.rate,
                        "folded": folded,
                        "initKeccak": digest,
                        "modules": addresses,
                        "bytes": len(data),
                        "gas": gas,
                        "floor": floor,
                        "intrinsic": 21000 + 4 * tokens,
                        "stages": stages,
                        "rejected": rejected,
                    }
                ),
                flush=True,
            )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("fixture", nargs="+", type=Path)
    p.add_argument("--rate", type=int, choices=PROFILES, default=5)
    p.add_argument("--folded", action="store_true")
    p.add_argument("--negative", action="store_true")
    p.add_argument("--emit", type=Path)
    p.add_argument("--warm", type=Path)
    p.add_argument("--solc", type=Path)
    args = p.parse_args()
    if not __debug__:
        p.error("the measurement harness requires assertions")
    run(
        args.fixture,
        PROFILES[args.rate],
        args.folded,
        args.warm,
        args.emit,
        args.negative,
        args.solc,
    )
