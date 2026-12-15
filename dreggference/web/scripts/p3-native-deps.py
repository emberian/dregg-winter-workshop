"""Compile the browser Plonky3 dependencies alone, in a dedicated directory.

Run in an empty directory via --work. The resulting --p3-target for
p3-native-build.py is WORK/target. Existing workspace locks and build
products stay unchanged. Supply a local Plonky3 checkout at 0d80373.
"""

import argparse
import json
import os
import subprocess
from pathlib import Path

PIN = "0d803737b681774186cd283b1fd2d8e493655c82"
ROOT = Path(__file__).resolve().parents[3]
MODULES = (
    "binary-field",
    "binary-pcs",
    "challenger",
    "keccak",
    "multilinear-util",
    "symmetric",
)


def manifest(p3):
    deps = "\n".join(
        f"p3-{k} = {{ path = {json.dumps(str(p3 / k))} }}" for k in MODULES
    )
    return f"""[workspace]
[package]
name = "dww-browser-p3-deps"
version = "0.1.0"
edition = "2024"
[dependencies]
{deps}
postcard = {{ version = "=1.2.0", default-features = false, features = ["alloc"] }}
serde_json = {{ version = "=1.0.157", default-features = false, features = ["alloc"] }}
rand = {{ version = "=0.10.4", default-features = false, features = ["std_rng"] }}

[profile.release]
codegen-units = 1
panic = "abort"
opt-level = 3
"""


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--p3", type=Path, default=Path.home() / "src/Plonky3")
    cli.add_argument("--work", type=Path, required=True)
    args = cli.parse_args()
    p3 = args.p3.resolve(strict=True)
    work = args.work.resolve()
    if (p3 / ".git").exists():
        revision = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=p3, text=True
        ).strip()
        if revision != PIN:
            cli.error(f"expected the checked Plonky3 version {PIN}")
    work.mkdir(parents=True, exist_ok=True)
    if any(work.iterdir()):
        cli.error("--work must be empty, reuse its target directly on subsequent runs")
    (work / "src").mkdir()
    (work / "src/lib.rs").write_text("#![no_std]\n")
    path = work / "Cargo.toml"
    path.write_text(manifest(p3))
    env = dict(
        os.environ,
        DSIG_THREADS="2",
        CARGO_BUILD_JOBS="2",
        CARGO_TARGET_DIR=str(work / "target"),
        RUSTFLAGS="-C target-feature=+simd128",
    )
    subprocess.run(
        [
            "cargo",
            "build",
            "--offline",
            "--release",
            "-j2",
            "--target",
            "wasm32-unknown-unknown",
            "--manifest-path",
            path,
        ],
        cwd=ROOT,
        env=env,
        check=True,
    )
    print("Browser Plonky3 target", work / "target")
