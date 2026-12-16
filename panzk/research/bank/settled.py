"""Compare independently proved edges with E's three actual Origin.finish results."""
import argparse
from pathlib import Path
import subprocess
import time

from certified import HERE, certified, check, load


def main(directory, proofs, cert):
    anchor = load(directory/"anchor.json")
    orders = load(directory/"policy.json")

    def verify(names, archive, *, corrupt=False):
        edge = load(directory/(names[0]+".json"))
        if corrupt:
            edge["signature"] = "00" * (len(edge["signature"])//2)
        return certified(anchor, [orders[name] for name in names], edge, proofs/archive,
                         "joined", cert, names == ["credit"])

    for name, result, archive in [("credit","fill","credit.bin"), ("expire","expire","expire.bin"),
                                  ("second","second","expire.bin")]:
        receipt = load(directory/(result+".result"))
        check({"duplicate checkpoint", "replayed outcome", "duplicate collection"}.issubset(
            receipt["rejected"]), "missing replay controls")
        start = time.monotonic()
        out = verify([name], archive)
        check(out["root"] == receipt["root"] and out["records"] == [receipt["checkpoint"]]
              and orders[name]["terms"] == receipt["terms"] and receipt["index"] == 0
              and not receipt["siblings"], "settlement mismatch")
        print(name, receipt["outcome"], out["root"], round(1000*(time.monotonic()-start),2), "ms")

    paired = verify(["expire","second"], "expire.bin")
    check(paired["records"] == [load(directory/(n+".result"))["checkpoint"]
                               for n in ["expire","second"]], "paired results")
    print("paired", paired["root"])
    for archive, corrupt in [("expire.bin", False), ("credit.bin", True)]:
        try:
            verify(["credit"], archive, corrupt=corrupt)
        except subprocess.CalledProcessError:
            continue
        raise ValueError("accepted foreign proof or damaged certificate")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("proofs", type=Path)
    parser.add_argument("--cert", type=Path, default=HERE.parents[2]/"consensus/agave/target/debug/frozen-cert")
    args = parser.parse_args()
    main(args.directory, args.proofs, args.cert)
