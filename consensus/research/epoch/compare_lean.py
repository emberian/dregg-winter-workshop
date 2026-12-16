"""Compare the sibling Lean client's fast certificates with native Agave.

Run with Python 3.11+ from a private Linux scratch containing the sibling
bootstrap/leanc, lib and rt. Arguments are boundary.json and frozen-cert.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

LEAN = """
import Solana.Alpenglow
import Encoding.Hex

def decideCert (slot weight version : UInt64) (key block sig bitmap : String) : IO Unit := do
  let voter : Snapshot.Voter :=
    ⟨ByteArray.empty, ByteArray.empty, weight, Hex.decode key, ByteArray.empty, 0⟩
  let signers := Alpenglow.signers (slot / 32) #[voter]
  let cert : Alpenglow.Certs :=
    ⟨"", slot, Hex.decode block, #[Hex.decode bitmap], #[Hex.decode sig], 0,
      Array.emptyWithCapacity 0, Array.emptyWithCapacity 0, ByteArray.empty,
      Array.emptyWithCapacity 0⟩
  IO.println (if Alpenglow.finalProven cert signers version then "yes" else "no")

def main : IO Unit := do
"""


def public_key(s):
    n = 0
    for char in s:
        n = n * 58 + "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".index(char)
    return n.to_bytes(48, "big").hex()


def compare(doc, native):
    program = LEAN
    expected = []
    for slot in (31, 32, 63, 64):
        edge = doc["proofs"][str(slot)]
        epoch = slot // 32
        [rank] = doc["samples"][epoch][epoch]["value"]["validators"]
        key = public_key(rank["blsPubkeyCompressed"])
        weight, version = int(rank["stake"]), int(doc["version"])
        block, sig, bitmap = (bytes.fromhex(edge[k]).hex() for k in ("block", "signature", "bitmap"))
        for height, power, network, target, verdict in (
            (slot, weight, version, block, True),
            (slot + 1, weight, version, block, False),
            (slot, weight, version ^ 1, block, False),
            (slot, weight, version, "00" * 32, False),
            (slot, 1, version, block, True),
        ):
            code = subprocess.run(
                [native, key, str(power), str(network), str(height), target, sig, bitmap],
                check=False,
            ).returncode
            if code != int(not verdict):
                raise ValueError(f"unexpected Agave result {code} at {slot}")
            expected.append("yes" if verdict else "no")
            program += f'  decideCert {height} {power} {network} "{key}" "{target}" "{sig}" "{bitmap}"\n'
    with tempfile.TemporaryDirectory(dir=".") as scratch:
        source = Path(scratch) / "Compare.lean"
        binary = source.with_suffix("")
        source.write_text(program)
        subprocess.run(["bootstrap/leanc", "-I", "rt", "-I", "lib", "-o", binary, source], check=True)
        received = subprocess.check_output([binary], text=True).splitlines()
    if received != expected:
        raise ValueError((expected, received))
    print(f"{len(expected)} matching native Agave and Lean fast-certificate decisions")


if __name__ == "__main__":
    compare(json.loads(Path(sys.argv[1]).read_text()), sys.argv[2])
