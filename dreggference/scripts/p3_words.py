"""Open the public product table as 17-variable Poly64, without a bit ring switch.

Use the warm Plonky3 rlibs at 0d80373 and matching Rust toolchain.
The source is a p3_wrapper.py fixture. The output must be a fresh directory.
At rate 5 the previous bit-based root, point and value are checked. The rate 8
schedule derives its own commitment and scalar transcript from products and packet.

RUSTUP_TOOLCHAIN=nightly python3 -B p3_words.py --rlib /path/libp3_binary_field-xxx.rlib /path/wallet
python3 -B p3_transcript.py --words --solc /path/solc-0.8.30 /path/wallet-words

This opens a polynomial evaluation on public proof rows. It establishes neither
the derivation of those rows nor privacy for a new witness.
"""

import argparse
import os
import shutil
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from p3_profile import NORMAL, PROFILES
from p3_transcript import index_text, payload, replay
from p3_wrapper import export_shape


def compile_kernel(lib, exe):
    deps = [
        "p3_binary_pcs",
        "p3_challenger",
        "p3_multilinear_util",
        "p3_matrix",
        "p3_symmetric",
        "p3_keccak",
        "p3_sumcheck",
        "p3_commit",
        "p3_whir",
        "postcard",
        "serde_json",
    ]
    externs = ["--extern", f"p3_binary_field={lib}"]
    for dep in deps:
        (dependency,) = lib.parent.glob(f"lib{dep}-*.rlib")
        externs.extend(["--extern", f"{dep}={dependency}"])
    env = dict(os.environ)
    # The upstream example and the workshop can use different compilers.
    # Scope this choice to the helper linked against Plonky3 only.
    if os.getenv("P3_RUSTUP_TOOLCHAIN"):
        env["RUSTUP_TOOLCHAIN"] = os.environ["P3_RUSTUP_TOOLCHAIN"]
    subprocess.run(
        [
            "rustc",
            "--edition=2024",
            "-C",
            "target-cpu=native",
            "-C",
            "codegen-units=1",
            "-C",
            "opt-level=1",
            "-L",
            f"dependency={lib.parent}",
            *externs,
            Path(__file__).with_suffix(".rs"),
            "-o",
            exe,
        ],
        check=True,
        env=env,
    )


def export(exe, fixture, dest, profile=NORMAL, dot=False):
    if dest.exists():
        raise FileExistsError(f"choose a fresh destination for {dest}")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=dest.parent) as temp:
        staging = Path(temp) / "verified"
        staging.mkdir()
        for name in (
            ("packet", "root", "products", "point", "value", "sumcheck")
            if profile == NORMAL
            else ("packet", "products")
        ):
            shutil.copyfile(fixture / f"{name}.bin", staging / f"{name}.bin")
        # Feed precisely the snapshot that will be exported. The kernel
        # commits the supplied words and recomputes the product argument.
        subprocess.run(
            [exe, staging, staging, str(profile.rate), "dot" if dot else "products"],
            check=True,
            stdout=subprocess.PIPE,
            env=dict(os.environ, DSIG_THREADS="2", RAYON_NUM_THREADS="1"),
        )
        export_shape(staging, direct_words=True, profile=profile)
        wire = payload(staging, words=True)
        trace = bytearray()
        response = replay(wire, trace=trace, words=True, profile=profile)
        assert trace == (staging / "trace.bin").read_bytes()
        assert response[:216] == bytes(216)
        (staging / "draws.bin").write_bytes(response)
        (staging / "indices.txt").write_text(index_text(response, profile))
        (staging / "transcript-input.bin").write_bytes(wire)
        staging.rename(dest)
    if not dot:
        print(dest, "verified and exported")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("fixtures", nargs="+", type=Path)
    cli.add_argument(
        "--out", type=Path, help="parent for new <fixture>-words directories"
    )
    source = cli.add_mutually_exclusive_group(required=True)
    source.add_argument("--rlib", type=Path, help="warm p3_binary_field rlib")
    source.add_argument(
        "--exe", type=Path, help="prebuilt p3_words.rs for the same revision"
    )
    cli.add_argument("--rate", type=int, choices=PROFILES, default=5)
    args = cli.parse_args()
    if not __debug__:
        cli.error("enable assertions")
    with TemporaryDirectory() as tmp:
        if args.rlib:
            exe = Path(tmp) / "p3_words"
            compile_kernel(args.rlib.resolve(), exe)
        else:
            exe = args.exe.resolve()
        for fixture in args.fixtures:
            dest = (args.out or fixture.parent) / (fixture.name + "-words")
            export(exe, fixture, dest, PROFILES[args.rate])
