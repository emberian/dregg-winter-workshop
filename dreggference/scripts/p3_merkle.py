"""Compile the Lean P3 binary MMCS kernel and check it on actual WHIR rows.

Inputs are the p3_wrapper export plus the three ordered lines of indices.txt
from the recorded P3 challenger. This program does not derive the challenges.
Use --emit DIR to export <fixture-name>.bin plus P3Merkle.init.bin and
Meter.init.bin. Reuse --warm DIR for subsequent tests with the same kernel.

The caller must derive the roots and all indices in original draw order, and
use precisely these row bytes in WHIR. Authentication sorts a private copy of
the indices and consumes one frontier-ordered boundary stream after all three
fixed-size frame headers. Reordering indices *with* their rows is deliberately
invisible here. The ordered challenger check has to happen outside the kernel.

At log rate 5, 104 target bits, 17 packed variables and folds 4/4/4, the
first codeword loses two domain bits then one, yielding depths 18/16/15.
Initial 43 x 16 base elements can share one table of 16 equality weights.
The next 53 rows contain 16 extension values each, or 795 interpolation
products. The WHIR checks over the additive domain also require the selector
weights at 43 x 13 and 31 x 9 coordinates. The last 22 rows each need a
direct evaluation of 32 coefficients, using 31 extension-by-base products.
The other sumchecks, OOD claims and transcript work are separate costs.
"""

import argparse
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from row_effects import local_osaka, transaction_sender, word

LEAN = Path(__file__).resolve().parents[1] / "lean"
SHAPE = [(18, 43, 128), (16, 31, 384), (15, 22, 384)]


def emit(root, profile=None):
    src = (LEAN / "Dreggference/Evm/P3Merkle.lean").read_text()
    file = root / "EmitMerkle.lean"
    file.write_text(
        src
        + """
open Dreggference.Evm EvmDsl
private def c := pushNat

-- Input = address padded to one word, then frame. The measured delta
-- includes data copy, cold call, status and return-value checks.
private def meter : EvmProg := {
  fns := #[]
  main := seqList [
    mstore (c 32) eGas,
    calldataCopy (c 64) (c 32) (eSub eCalldataSize (c 32)),
    require (seqList [c 32,c 0,eSub eCalldataSize (c 32),c 64,
      eCalldataLoad (c 0),eGas,.prim (.coreOp 0xfa)]) "CallFailed()",
    require (eEq (eMload (c 0)) (c 1)) "WrongResult()",
    mstore (c 0) (eSub (eMload (c 32)) eGas),
    c 32, c 0, .halt .returnOp]
}

def main (args : List String) : IO Unit := do
  let dir := args.head!
  for (name,program) in [("P3Merkle",P3Merkle.prog),("Meter",meter)] do
    let bytes ← match program.compile with
      | .ok code => pure code
      | .error msg => throw (IO.userError msg)
    let .ok init := wrapCreationBytecode bytes | throw (IO.userError "invalid init")
    IO.println s!"{name} {bytes.size} bytes"
    IO.FS.writeBinFile s!"{dir}/{name}.init.bin" init
"""
    )
    if profile is not None:
        schedule = " ".join(str(n) for n in (profile.depths[0], *profile.counts))
        original = file.read_text()
        assert original.count('("P3Merkle",P3Merkle.prog)') == 1
        file.write_text(
            original.replace(
                '("P3Merkle",P3Merkle.prog)',
                f'("P3Merkle",P3Merkle.scheduled {schedule})',
            )
        )
    subprocess.run(
        ["lake", "env", "lean", "-j1", "-s65536", "--run", file, root],
        cwd=LEAN,
        env=dict(os.environ, LEAN_NUM_THREADS="1"),
        check=True,
    )


def frames(path):
    indices = [
        [int(n) for n in line.split()]
        for line in (path / "indices.txt").read_text().splitlines()
    ]
    # Match the ordered challenge replay from p3_transcript, when exported.
    draws = path / "draws.bin"
    if draws.exists():
        response = draws.read_bytes()
        assert len(response) == 1152
        assert response[768:] == b"".join(
            j.to_bytes(4, "big") for group in indices for j in group
        )
    data = bytearray()
    controls = {}
    paths = []
    for i, ((depth, count, width), query) in enumerate(
        zip(SHAPE, indices, strict=True)
    ):

        def read(name, i=i):
            return (path / f"tree{i}-{name}.bin").read_bytes()

        root, rows, siblings = read("root"), read("rows"), read("siblings")
        assert len(root) == 32 and len(rows) == count * width and len(query) == count
        if i == 0:
            # Postcard encodes the one-digest cap with a length byte.
            assert (path / "root.bin").read_bytes() == b"\x01" + root
        assert all(0 <= j < 2**depth for j in query)
        # Check the number of boundary digests before using the export.
        frontier = set(query)
        branches = 0
        for _ in range(depth):
            branches += len({j // 2 for j in frontier})
            frontier = {j // 2 for j in frontier}
        expected = branches + 1 - len(set(query))
        assert len(siblings) == 32 * expected
        print(
            "tree",
            i,
            "draws",
            count,
            "unique",
            len(set(query)),
            "siblings",
            expected,
            "parents",
            branches,
        )
        for label, part in [
            ("root", root),
            ("rows", rows),
            ("index", b"".join(j.to_bytes(4, "big") for j in query)),
        ]:
            controls[i, label] = len(data)
            data.extend(part)
        paths.append(siblings)
    assert len(data) == 26336
    for i, siblings in enumerate(paths):
        controls[i, "siblings"] = len(data)
        data.extend(siblings)
    return bytes(data), controls


def test(root, data, controls):
    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        target = send((root / "P3Merkle.init.bin").read_bytes())["contractAddress"]
        meter = send((root / "Meter.init.bin").read_bytes())["contractAddress"]

        def call(addr, payload):
            return int(
                rpc("eth_call", {"to": addr, "data": "0x" + payload.hex()}, "latest"),
                16,
            )

        assert call(target, data) == 1
        measured = call(meter, word(int(target, 16)) + data)
        gas = int(send(data, target)["gasUsed"], 16)
        tokens = 4 * len(data) - 3 * data.count(0)
        intrinsic = 21000 + 4 * tokens
        floor = 21000 + 10 * tokens
        print(
            f"bytes={len(data)} zeros={data.count(0)} gas={gas} intrinsic={intrinsic} floor={floor} call={measured}"
        )
        assert gas >= floor and gas <= max(floor, intrinsic + measured)

        def refuse(payload):
            try:
                call(target, payload)
            except RuntimeError as err:
                assert "revert" in str(err).lower(), err
            else:
                raise AssertionError("accepted altered Merkle frame")

        for (i, label), at in controls.items():
            altered = bytearray(data)
            altered[at + (3 if label == "index" else 0)] ^= 1
            refuse(altered)
        refuse(data[:-1])
        refuse(data + b"\0")
        bad = bytearray(data)
        bad[controls[0, "index"]] = 1
        refuse(bad)
        send(bad, target, False)
        bad = bytearray(data)
        pos = controls[1, "index"]
        bad[pos : pos + 4] = bad[pos + 4 : pos + 8]
        refuse(bad)
        print("16 mutations refused")

        # Membership checks the set. Transcript order is a different test.
        reordered = bytearray(data)
        for key, width in [("index", 4), ("rows", SHAPE[0][2])]:
            offset = controls[0, key]
            reordered[offset : offset + 2 * width] = (
                data[offset + width : offset + 2 * width]
                + data[offset : offset + width]
            )
        assert reordered != data and call(target, reordered) == 1

        # Test repeated draws even if the actual P3 challenge has none.
        # Identical leaves everywhere make the boundary hashes independent
        # of the node positions. This synthetic test has a single path per
        # tree, with distinct sibling counts from either recorded trace.
        def keccak(x):
            return bytes.fromhex(rpc("web3_sha3", "0x" + x.hex())[2:])

        repeat, paths = bytearray(), bytearray()
        for depth, count, width in SHAPE:
            row = bytes(width)
            digest = keccak(row)
            for _ in range(depth):
                paths.extend(digest)
                digest = keccak(digest + digest)
            repeat.extend(digest + row * count + bytes(4 * count))
        assert call(target, repeat + paths) == 1
        repeat[controls[0, "rows"] + SHAPE[0][2]] ^= 1
        refuse(repeat + paths)
        print(
            "paired reorder and matching repeats accepted, conflicting repeat refused"
        )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("--emit", type=Path)
    parser.add_argument("--warm", type=Path)
    args = parser.parse_args()
    raw, controls = frames(args.fixture)
    with TemporaryDirectory() as temp:
        root = args.warm or Path(temp)
        if not args.warm:
            emit(root)
        test(root, raw, controls)
        if args.emit:
            args.emit.mkdir(exist_ok=True, parents=True)
            if root.resolve() != args.emit.resolve():
                for name in ("P3Merkle.init.bin", "Meter.init.bin"):
                    (args.emit / name).write_bytes((root / name).read_bytes())
            (args.emit / (args.fixture.name + ".bin")).write_bytes(raw)
