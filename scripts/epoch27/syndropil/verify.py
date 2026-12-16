"""Verify with an independently pinned local trunk. No provider feature file.

Local six-CPU setup is described in docs/notes/syndropil/adapter-proof.md.
"""
from argparse import ArgumentParser
from hashlib import file_digest
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

MODEL = "e0fc5f3d47b9c926d52677d303b19df356a2376614b3e1cb9973865fc04ca431"


def verify(model, engine, checker, answer, proof, nonce, pin, width):
    # The application must choose its own executables, release pin and nonce.
    # The engine fixes the public prompt and feature extraction policy.
    ids = answer.read_bytes()
    if len(ids) != 256 or nonce.stat().st_size != 32:
        raise ValueError("expected 64 IDs and one 32-byte job nonce")
    with model.open("rb") as f:
        if file_digest(f, "sha256").hexdigest() != MODEL:
            raise ValueError("wrong public model")
    with TemporaryDirectory() as temp:
        features = Path(temp)/"buyer"
        run(["taskset", "-c", "0-5", engine, model, "64", "--features", features],
            input=ids, check=True)
        run([checker, "--bonsai-equilibrium", "verify", str(width), features,
             nonce, pin, proof], input=b"", check=True)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for name in ("model","engine","checker","answer","proof","nonce"):
        p.add_argument(name,type=Path)
    p.add_argument("pin")
    p.add_argument("--width",choices=[1,8,64],type=int,default=64)
    verify(**vars(p.parse_args()))
