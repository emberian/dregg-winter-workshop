"""Compile the synthetic salted bridge against existing release dependencies; no Cargo build."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--deps", required=True, type=Path)
p.add_argument("--cosets", action="store_true", help="compare dense and coset-local rate-8 commitments")
a = p.parse_args()
flags = []
extras = ("p3_binary_dft", "p3_symmetric") if a.cosets else ()
for name in ("p3_binary_field", "p3_binary_pcs", "p3_commit", "p3_field", "p3_keccak", "p3_matrix", "p3_merkle_tree", "p3_multilinear_util", "p3_whir", "postcard", "rand", *extras):
    (lib,) = a.deps.resolve().glob(f"lib{name}-*.rlib")
    flags += ["--extern", f"{name}={lib}"]
env = dict(os.environ, DSIG_THREADS="2", RAYON_NUM_THREADS="1" if a.cosets else "2", RUSTUP_TOOLCHAIN="nightly")
with TemporaryDirectory(prefix="p3-salted-probe-") as folder:
    exe = Path(folder) / "probe"
    name = "p3_coset_probe.rs" if a.cosets else "p3_salted_probe.rs"
    subprocess.run(["rustc", "--edition=2024", "-O", "-C", "target-cpu=native", "-C", "codegen-units=1", "-L", f"dependency={a.deps.resolve()}", *flags, Path(__file__).with_name(name), "-o", exe], env=env, check=True)
    if a.cosets:
        results = {}
        for mode in ("dense", "stream"):
            out = Path(folder) / f"{mode}.bin"
            time = ["/usr/bin/time", "-l"] if sys.platform == "darwin" else []
            subprocess.run([*time, exe, mode, out], env=env, check=True)
            results[mode] = out.read_bytes()
        if results["dense"] != results["stream"]:
            raise ValueError("different roots or multiproofs")
        print("Root, 27 salted rows and pruned path bytes match")
    else:
        subprocess.run([exe], env=env, check=True)
