"""Compile, meter and check the P3Wide EvmDsl arithmetic on local Osaka."""

import argparse
import os
import subprocess
import time
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from native_basis import transport
from p3_fold import mul, pack, pack64
from row_effects import local_osaka, transaction_sender

LEAN = Path(__file__).resolve().parents[1] / "lean"
MAIN = """
open Dreggference.Evm EvmDsl P3Wide
namespace WideTest
def c := pushNat
def ld (i:Nat) := eMload (c i)
def put (i:Nat) := mstore (c i)
def input := 0x440
def output := 0x460
def tab := 0x1000
def out := 0x11000
def probe : EvmProg := {
  fns:=P3Wide.fns
  main:=seqList [
    init tab,
    put input (c 0),put output (c out),
    whileDo (eLt (ld input) eCalldataSize) (seqList [
      put 0x500 (readF tab (ld input)),
      calldataCopy (c 0x540) (eAdd (ld input) (c 24)) (c 24),
      put 0x520 (readMem tab (c 0x540)),
      seqList (([ld 0x500,ld 0x520,times (ld 0x500) (ld 0x520),square (ld 0x500),
        times (times (ld 0x500) (ld 0x520)) (times (ld 0x520) (ld 0x500)),
        scale (ld 0x500) (eCalldataLoad (eAdd (ld input) (c 48))),
        readK tab (ld input), readMemK tab (c 0x540),
        times (readF tab (ld input)) (square (readMem tab (c 0x540)))] : List EvmStmt).zipIdx.map
        fun (v,j) => mstore (eAdd (ld output) (c (32*j))) v),
      put input (eAdd (ld input) (c 80)),put output (eAdd (ld output) (c 288))]),
    eSub (ld output) (c out),c out,.halt .returnOp]
}
theorem probe_refines (code : ByteArray)
    (hc : probe.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (probe.eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty
#assert_std_axioms probe_refines

def meter : EvmProg := {
  fns:=P3Wide.fns
  main:=seqList [
    put 0x500 (eCalldataLoad (c 0)),
    put 0x520 (eCalldataLoad (c 32)),
    put input (eCalldataLoad (c 64)),
    whileDo (ld input) (seqList [
      put 0x500 (times (ld 0x500) (ld 0x520)),
      put input (eSub (ld input) (c 1))]),
    c 32,c 0x500,.halt .returnOp]
}
end WideTest

def main (args : List String) : IO Unit := do
  for (name,program) in [("probe",WideTest.probe),("meter",WideTest.meter)] do
    let bytes ← match program.compile with
      | .ok code => pure code
      | .error msg => throw (IO.userError msg)
    let .ok code := wrapCreationBytecode bytes | throw (IO.userError "invalid init")
    IO.println s!"{name} {bytes.size} runtime bytes"
    IO.FS.writeBinFile s!"{args.head!}/{name}.bin" code
"""


def emit(tmp):
    script = tmp / "Probe.lean"
    script.write_text((LEAN / "Dreggference/Evm/P3Wide.lean").read_text() + MAIN)
    slot = Path("/tmp/dww-jaune-slot")
    start = time.monotonic()
    while True:
        try:
            slot.mkdir()
            break
        except FileExistsError:
            if time.monotonic() - start > 120:
                raise TimeoutError(f"{slot} busy")
            time.sleep(0.5)
    try:
        subprocess.run(
            ["lake", "env", "lean", "-j1", "-s65536", "--run", script, tmp],
            cwd=LEAN,
            env=dict(os.environ, DSIG_THREADS="2", LEAN_NUM_THREADS="1"),
            check=True,
        )
    finally:
        slot.rmdir()


def word(x):
    return x.to_bytes(32, "big")


def run(paths, tmp):
    emit(tmp)
    rng = Random(192)
    maxval = (1 << 192) - 1
    pairs = [(1 << k, maxval) for k in range(192)] + [(maxval, maxval), (0, maxval)]
    pairs.extend((rng.getrandbits(192), rng.getrandbits(192)) for _ in range(256))
    for path in paths:
        raw = (path / "draws.bin").read_bytes()
        assert len(raw) >= 768
        for i in range(32):
            pairs.append(
                (
                    int.from_bytes(raw[24 * i : 24 * i + 24], "little"),
                    int.from_bytes(raw[24 * (31 - i) : 24 * (32 - i)], "little"),
                )
            )
    inputs = bytearray()
    results = bytearray()
    for x, y in pairs:
        k = rng.choice([1, 0x19C9369F278ADC03, 0])
        assert transport(k) < 1 << 32
        inputs.extend(
            x.to_bytes(24, "little") + y.to_bytes(24, "little") + word(pack64(k))
        )
        xy = mul(x, y)
        values = [
            x,
            y,
            xy,
            mul(x, x),
            mul(xy, xy),
            mul(x, k),
            x & ((1 << 64) - 1),
            y & ((1 << 64) - 1),
            mul(x, mul(y, y)),
        ]
        results.extend(b"".join(word(pack(v)) for v in values))

    with local_osaka() as rpc:
        send = transaction_sender(rpc)
        probe, bench = [
            send((tmp / f"{key}.bin").read_bytes())["contractAddress"]
            for key in ("probe", "meter")
        ]

        def evaluate(target, data):
            return bytes.fromhex(
                rpc("eth_call", {"to": target, "data": "0x" + data.hex()}, "latest")[2:]
            )

        for start in range(0, len(pairs), 64):
            data = bytes(inputs[80 * start : 80 * (start + 64)])
            got = evaluate(probe, data)
            expected = results[288 * start : 288 * (start + 64)]
            assert len(got) == len(expected)
            if got != expected:
                i = (
                    next(i for i, (a, b) in enumerate(zip(got, expected)) if a != b)
                    // 32
                )
                raise AssertionError(
                    (
                        start + i // 9,
                        i % 9,
                        got[32 * i : 32 * i + 32].hex(),
                        expected[32 * i : 32 * i + 32].hex(),
                    )
                )
        print("native differential passed", len(pairs), "pairs")
        for target, base, step, sequence in [
            (probe, b"", 80, (1, 61)),
            (bench, word(pack(maxval)) * 2, 0, (1, 201)),
        ]:
            gas = []
            for n in sequence:
                data = base + (bytes(inputs[: n * step]) if step else word(n))
                if not step:
                    v = maxval
                    for _ in range(n):
                        v = mul(v, maxval)
                    assert evaluate(target, data) == word(pack(v))
                gas.append(
                    int(send(data, target)["gasUsed"], 16)
                    - 21000
                    - 16 * len(data)
                    + 12 * data.count(0)
                )
            print(
                "probe" if step else "mul",
                "gas",
                gas,
                "increment",
                (gas[1] - gas[0]) / (sequence[1] - sequence[0]),
            )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("paths", type=Path, nargs="*")
    p.add_argument("--work", type=Path)
    args = p.parse_args()
    if args.work:
        run(args.paths, args.work)
    else:
        with TemporaryDirectory() as directory:
            run(args.paths, Path(directory))
