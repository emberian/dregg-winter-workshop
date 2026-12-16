"""Compare independently proved edges with E's three actual Origin.finish results."""
import argparse
import json
import tempfile
from pathlib import Path
import subprocess
import time

from certified import HERE, certified, check, load


def main(directory, proofs, cert, generate, schedule):
    if (directory/"changes.json.gz").exists():
        pins = load(directory/"pins.json")
        anchor, orders = pins["anchor"], pins["policy"]
        files = load(directory/"changes.json.gz")
        receipts = load(directory/"results.json")
    else:
        anchor = load(directory/"anchor.json")
        orders = load(directory/"policy.json")
        files = {n: load(directory/n) for n in ("credit.json", "expire.json", "second.json")}
        receipts = {n: load(directory/(n+".result")) for n in ("fill","expire","second")}
        for r in receipts.values():
            check(r["index"]==0 and not r["siblings"], "expected singletons")

    if generate:
        proofs.mkdir(exist_ok=False)
        with tempfile.TemporaryDirectory() as scratch:
            for name in ("credit", "expire"):
                source = Path(scratch)/(name+".json")
                source.write_text(json.dumps(files[name+".json"]))
                subprocess.run([HERE/"target/release/bank-xof", "prove", source,
                                proofs/(name+".bin"), schedule], check=True)
    # Drop all other evidence, especially the marker creation.
    edges = {n:files[n+".json"] for n in ("credit","expire","second")}
    del files

    def verify(names, archive, *, corrupt=False):
        edge = dict(edges[names[0]])
        if corrupt:
            edge["signature"] = "00" * (len(edge["signature"])//2)
        return certified(anchor, [orders[name] for name in names], edge, proofs/archive,
                         schedule, cert, names == ["credit"])

    for name, result, archive in [("credit","fill","credit.bin"), ("expire","expire","expire.bin"),
                                  ("second","second","expire.bin")]:
        receipt = receipts[result]
        check({"duplicate checkpoint", "replayed outcome", "duplicate collection"}.issubset(
            receipt["rejected"]), "missing replay controls")
        start = time.monotonic()
        out = verify([name], archive)
        check(out["root"] == receipt["root"] and out["records"] == [receipt["checkpoint"]]
              and orders[name]["terms"] == receipt["terms"] and receipt["terminal_pin"]=="00"*32, "settlement mismatch")
        print(name, receipt["outcome"], out["root"], round(1000*(time.monotonic()-start),2), "ms")

    paired = verify(["expire","second"], "expire.bin")
    check(paired["records"] == [receipts[n]["checkpoint"]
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
    parser.add_argument("--generate", action="store_true", help="create a new output directory and prove both slots")
    parser.add_argument("--schedule", default="joined")
    args = parser.parse_args()
    main(args.directory, args.proofs, args.cert, args.generate, args.schedule)
