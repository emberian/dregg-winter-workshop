"""Price an illustrative packed CHP1 envelope from the Rust cohort test fixtures.

There is no EVM spend verifier for this format. Use this to compare public data
and proof sizes. The packet includes the prefix digest even though a verifier
that reconstructs the digest could omit it. No fee terms or note delivery.
"""
import argparse
from pathlib import Path

from settlement_budget import costs


def packet(directory, count):
    def load(part):
        return (directory / f"{count}-{part}.bin").read_bytes()

    statement, rows, proof = map(load, ("statement", "rows", "proof"))
    if len(statement) != 192 or len(rows) != 48 * count or not proof.startswith(b"CHP1"):
        raise ValueError("Expected a CHP1 fixture from growth_keeps_the_same_nullifier")
    # All three test groups begin at the same aligned absolute index.
    return (128).to_bytes(8, "big") + bytes([count]) + statement + rows + proof


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="COHORT_FIXTURES output directory")
    args = parser.parse_args()
    print("funded     proof    packet   intrinsic    gas floor")
    for n in (1, 16, 64):
        data = packet(args.directory, n)
        intrinsic, floor, _ = costs(data)
        print(f"{n:6} {len(data)-201-48*n:9,} {len(data):9,} {intrinsic:11,} {floor:12,}")
