"""Test fixed-coin linear blinding conditions of direct Plonky3 payments.
Pass a directory with plan.bin and one or more public proof fixture directories
containing program.bin, public.bin, proof.bin. No private words are consumed.
"""

import argparse
import struct
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from p3_native_pcs import replay
from p3_profile import PROFILES
from p3_transcript import cast_hash


def data(path, plan, rate, folded=False):
    def raw(name):
        return (path / (name + ".bin")).read_bytes()

    stmt, proof = raw("public"), raw("proof")
    assert len(stmt) == 352 and len(proof) > 6100
    vk = cast_hash(
        b"DREGG/P3/NATIVE/v1".ljust(32, b"\0")
        + cast_hash(plan)
        + bytes([rate | (128 if folded else 0)])
    )
    assert vk == raw("program")
    h = cast_hash(vk + stmt + proof[:32])
    pos = 32

    def draw(n=0):
        nonlocal h, pos
        h = cast_hash(h + proof[pos : pos + n * 24])
        pos += n * 24
        return h[:24]

    for _ in range(22):
        draw()
    u = [draw(5 if i == 0 else 3) for i in range(22)]
    gamma, eta = draw(3), draw()
    s = draw(1)
    v = [draw(2) for _ in range(22)] + [s]
    assert pos == 2816
    point = b"".join(reversed(v))
    wire = proof[:32] + point + proof[pos + 24 : pos + 24 + 3256]
    draws = replay(wire, profile=PROFILES[rate])
    return b"".join(u + [gamma, eta] + v) + struct.pack("<I", rate) + draws


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("fixtures", type=Path, nargs="+")
    cli.add_argument("--plan", type=Path, required=True)
    cli.add_argument("--rate", type=int, choices=[5, 8], default=5)
    cli.add_argument("--rlib", type=Path)
    cli.add_argument("--folded", action="store_true")
    cli.add_argument("--kernel", type=Path)
    args = cli.parse_args()
    if not __debug__:
        cli.error("assertions are required")
    with TemporaryDirectory() as td:
        exe = (args.kernel or (Path(td) / "rank")).resolve()
        if not exe.exists():
            if not args.rlib:
                cli.error("--rlib needed when compiling a new checker")
            lib = args.rlib.resolve()
            subprocess.run(
                [
                    "rustc",
                    "--edition=2024",
                    "-C",
                    "codegen-units=1",
                    "-C",
                    "target-cpu=native",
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
            )
        plan = args.plan.read_bytes()
        for fixture in args.fixtures:
            print(fixture, flush=True)
            subprocess.run(
                [exe],
                input=plan + data(fixture, plan, args.rate, args.folded),
                check=True,
            )


if __name__ == "__main__":
    main()
