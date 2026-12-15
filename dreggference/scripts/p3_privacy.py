"""Compile and exercise the fixed-tape algebraic sampler and coupling.

Public-only packet directories check the linear part. A synthetic words.bin
also enables the full gate/wiring coupling. No data is written from either
kind of fixture. Independent seeds are used for each sample.
"""

import argparse
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory


def compile_check(deps, exe):
    flags = []
    for name in ("p3_binary_field", "p3_keccak", "p3_symmetric"):
        (lib,) = deps.glob(f"lib{name}-*.rlib")
        flags += ["--extern", f"{name}={lib}"]
    subprocess.run(
        [
            "rustc",
            "--edition=2024",
            "--cfg",
            "p3_privacy_test",
            "-O",
            "-C",
            "target-cpu=native",
            "-C",
            "codegen-units=1",
            "-L",
            f"dependency={deps}",
            *flags,
            Path(__file__).with_name("p3_privacy_check.rs"),
            "-o",
            exe,
        ],
        env=dict(os.environ, DSIG_THREADS="2", RUSTUP_TOOLCHAIN="nightly"),
        check=True,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("packets", type=Path, nargs="+")
    p.add_argument("--plan", type=Path, required=True)
    p.add_argument("--rate", type=int, choices=(5, 8), default=5)
    p.add_argument("--folded", action="store_true")
    p.add_argument("--repeat", type=int, choices=range(1, 17), default=1)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--deps", type=Path)
    g.add_argument("--exe", type=Path)
    a = p.parse_args()
    with TemporaryDirectory() as folder:
        exe = a.exe.resolve(strict=True) if a.exe else Path(folder) / "check"
        if a.deps:
            compile_check(a.deps.resolve(strict=True), exe)
        for _ in range(a.repeat):
            subprocess.run(
                [exe, a.plan, str(a.rate), str(int(a.folded)), *a.packets],
                env=dict(os.environ, DSIG_THREADS="2", RAYON_NUM_THREADS="1"),
                check=True,
            )
