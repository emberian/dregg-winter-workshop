"""Test fixed-coin linear blinding conditions of direct Plonky3 payments.
Pass a directory with plan.bin and one or more public proof fixture directories
containing program.bin, public.bin, proof.bin. No private words are consumed.
"""

import argparse
import os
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
    cli.add_argument(
        "--negative", action="store_true", help="exercise three failed rank conditions"
    )
    cli.add_argument(
        "--compare",
        action="store_true",
        help="check against independent Python challenge replay",
    )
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
            deps = ["--extern", f"p3_binary_field={lib}"]
            for name in ("p3_symmetric", "p3_keccak"):
                (dependency,) = lib.parent.glob(f"lib{name}-*.rlib")
                deps.extend(["--extern", f"{name}={dependency}"])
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
                    *deps,
                    Path(__file__).with_name("p3_native_hiding_check.rs"),
                    "-o",
                    exe,
                ],
                check=True,
            )
        env = os.environ.copy()
        for name in ("P3_COMPARE_TRANSCRIPT", "P3_NEGATIVE_RANK"):
            env.pop(name, None)
        if args.compare:
            env["P3_COMPARE_TRANSCRIPT"] = "1"
        if args.negative:
            env["P3_NEGATIVE_RANK"] = "1"
        for fixture in args.fixtures:
            reference = (
                data(fixture, args.plan.read_bytes(), args.rate, args.folded)
                if args.compare
                else None
            )
            subprocess.run(
                [exe, args.plan, str(args.rate), "1" if args.folded else "0", fixture],
                input=reference,
                env=env,
                check=True,
            )


if __name__ == "__main__":
    main()
