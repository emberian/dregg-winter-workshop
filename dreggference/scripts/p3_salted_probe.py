"""Compile the synthetic salted bridge against existing release dependencies; no Cargo build."""
import argparse
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--deps", required=True, type=Path)
a = p.parse_args()
flags = []
for name in ("p3_binary_field", "p3_binary_pcs", "p3_commit", "p3_field", "p3_keccak", "p3_matrix", "p3_merkle_tree", "p3_multilinear_util", "p3_whir", "postcard", "rand"):
    (lib,) = a.deps.resolve().glob(f"lib{name}-*.rlib")
    flags += ["--extern", f"{name}={lib}"]
env = dict(os.environ, DSIG_THREADS="2", RAYON_NUM_THREADS="2", RUSTUP_TOOLCHAIN="nightly")
with TemporaryDirectory(prefix="p3-salted-probe-") as folder:
    exe = Path(folder) / "probe"
    subprocess.run(["rustc", "--edition=2024", "-O", "-C", "target-cpu=native", "-C", "codegen-units=1", "-L", f"dependency={a.deps.resolve()}", *flags, Path(__file__).with_suffix(".rs"), "-o", exe], env=env, check=True)
    subprocess.run([exe], env=env, check=True)
