"""Build the isolated DWWP3S02 transfer test against warm Plonky3 libraries."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from p3_native_trace import Plan

REV = "0d803737b681774186cd283b1fd2d8e493655c82"
PLAN = "07340c5a7d93b81857cbd52a6c348c692cebba58ca11f5e59eeca07c8a683e48"
PUBLIC = "c3d4bd8b11382936a9d29a824ffde7075bd09bcf95b9d8496f4eea42728d39c2"
PACKET = "e075db505337e293a84f92c7d767404340c356709e01f09790400be67e5fd2cf"
WORDS = "f7ce5ec568f1913494563f218c263715ae4bc97c02d57f45a7c29be12abc158c"


def pinned(data, expected):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"expected test fixture with SHA-256 {expected}")
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--deps", type=Path, required=True)
    p.add_argument("--transfer", type=Path, required=True)
    args = p.parse_args()
    deps = args.deps.resolve(strict=True)
    if (deps.parents[2] / "rev").read_text().strip() != REV:
        p.error("expected the pinned Plonky3 source tree")
    flags = []
    for name in (
        "p3_binary_field", "p3_binary_pcs", "p3_challenger", "p3_keccak",
        "p3_merkle_tree", "p3_multilinear_util", "p3_sumcheck", "p3_symmetric",
        "p3_whir", "postcard", "rand",
    ):
        (lib,) = deps.glob(f"lib{name}-*.rlib")
        flags += ["--extern", f"{name}={lib}"]
    env = dict(os.environ, DSIG_THREADS="2", RAYON_NUM_THREADS="1",
               RUSTUP_TOOLCHAIN="nightly")
    with TemporaryDirectory(prefix="dww-p3-salted-") as folder:
        base = Path(folder)
        exe = base / "wire"
        plan = base / "plan.bin"
        plan.write_bytes(pinned(Plan().encode(), PLAN))
        statement = pinned((args.transfer / "public.bin").read_bytes(), PUBLIC)
        witness = pinned((args.transfer / "words.bin").read_bytes(), WORDS)
        subprocess.run([
            "rustc", "--edition=2024", "-O", "-C", "target-cpu=native",
            "-C", "codegen-units=1", "-L", f"dependency={deps}", *flags,
            Path(__file__).with_suffix(".rs"), "-o", exe,
        ], check=True, env=dict(env, P3_SALTED_PLAN=str(plan)))
        packet = subprocess.check_output([exe, "prove"], input=statement + witness, env=env)
        subprocess.run([exe, "check"], input=statement + packet, env=env, check=True)
        pinned(packet, PACKET)
        print(f"transfer {len(packet)} bytes sha256={hashlib.sha256(packet).hexdigest()}")


if __name__ == "__main__":
    main()
