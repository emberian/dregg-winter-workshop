"""Emit and meter the Lean GF320 product reducer against Plonky3's real high point."""

import argparse
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from row_effects import local_osaka, sig, transaction_sender
from row_tower import LEAN, constants


def emit(root, dot=False):
    # Use the warm RowScalar dependency. Load only the pages above it from
    # source so the run neither requires nor mutates any shared build.
    directory = LEAN / "Dreggference/Evm"

    def module(name):
        src = (directory / (name + ".lean")).read_text()
        return "\n".join(
            s for s in src.splitlines() if not s.startswith("import ")
        ).split("\ndef main (")[0]

    forward, back = constants()
    program = "import Dreggference.Evm.RowScalar\n" + "\n".join(
        module(n) for n in ("RowPage", "RowTower", "RowBinary", "P3Products")
    )
    script = root / "Products.lean"
    script.write_text(
        program
        + f"""
open Dreggference.Evm

def main (args : List String) : IO Unit := do
  let prog := P3Products.prog {forward} {back} {str(dot).lower()}
  let code ← match prog.compile with
    | .ok code => pure code
    | .error msg => throw (IO.userError msg)
  let .ok init := wrapCreationBytecode code | throw (IO.userError "init failed")
  IO.println s!"P3Products runtime {{code.size}} bytes"
  IO.FS.writeBinFile args.head! init
"""
    )
    path = root / "P3Products.init.bin"
    subprocess.run(
        ["lake", "env", "lean", "-j1", "-s65536", "--run", script, path],
        cwd=LEAN,
        env=dict(os.environ, LEAN_NUM_THREADS="1"),
        check=True,
    )
    return path.read_bytes()


def payload(path, rpc):
    raw = lambda name: (path / (name + ".bin")).read_bytes()
    subject = bytes.fromhex(rpc("web3_sha3", "0x" + raw("packet").hex())[2:])
    binding = subject + raw("root")
    return sig("reduceProducts()") + binding + raw("sumcheck"), binding + raw(
        "point"
    ) + raw("value")


def test(init, paths):
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        target = send(init)["contractAddress"]

        def read(tx):
            out = rpc("eth_call", {"to": target, "data": "0x" + tx.hex()}, "latest")
            return bytes.fromhex(out[2:])

        for path in paths:
            data, expected = payload(path, rpc)
            got = read(data)
            assert got == expected, (
                got[:65] == expected[:65],
                got[65:-24] == expected[65:-24],
                got[-24:].hex(),
                expected[-24:].hex(),
            )
            gas = int(send(data, target)["gasUsed"], 16)
            samples = [data[:-1], data + b"\0"]
            for i in [0, 4, 36, 37] + [69 + i * 24 for i in range(54)]:
                bad = bytearray(data)
                bad[i] ^= 1
                samples.append(bad)
            for bad in samples:
                send(bad, target, False)
            print(
                path.name,
                "bytes",
                len(data),
                "gas",
                gas,
                "mutations refused",
                len(samples),
                "pending weighted claim",
                len(got),
                "bytes",
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", nargs="+", type=Path)
    parser.add_argument("--emit", type=Path)
    args = parser.parse_args()
    with TemporaryDirectory() as directory:
        code = emit(Path(directory))
    test(code, args.fixtures)
    if args.emit:
        with args.emit.open("xb") as f:
            f.write(code)
